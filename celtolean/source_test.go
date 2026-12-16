package celtolean

import (
	"slices"
	"strings"
	"testing"
)

func TestMixedNumericOperandFamilies(t *testing.T) {
	tests := []struct {
		expr string
		attr PathAttr
		want string
	}{
		{`this == 9007199254740993`, PathDouble,
			`Cel.Numeric.equal (Cel.Numeric.ofFloat x) (Cel.Numeric.ofInt64 (9007199254740993 : Int64))`},
		{`this != 18446744073709551615u`, PathDouble,
			`!(Cel.Numeric.equal (Cel.Numeric.ofFloat x) (Cel.Numeric.ofUInt64 (18446744073709551615 : UInt64)))`},
		{`this < 9007199254740993`, PathFloat,
			`(if h : Cel.Numeric.orderOk (Cel.Numeric.ofFloat x.toFloat) (Cel.Numeric.ofInt64 (9007199254740993 : Int64)) then Cel.Numeric.less (Cel.Numeric.ofFloat x.toFloat) (Cel.Numeric.ofInt64 (9007199254740993 : Int64)) else False)`},
	}
	for _, test := range tests {
		got, err := Translate(test.expr, Options{PathAttrs: map[string]PathAttr{"": test.attr}})
		if err != nil {
			t.Fatal(err)
		}
		if got.Lean != test.want {
			t.Errorf("%s: got %s; want %s", test.expr, got.Lean, test.want)
		}
	}
}

func TestOriginalSourceTree(t *testing.T) {
	cases := []struct {
		source, expression string
		depth              int
	}{
		{`this + 1 > 0`, `(.call "_>_" none [(.call "_+_" none [(.ident "this"), (.literal (.signed (1)))]), (.literal (.signed (0)))])`, 3},
		{`this.all(x, x > 0)`, `(.call "all" (some (.ident "this")) [(.ident "x"), (.call "_>_" none [(.ident "x"), (.literal (.signed (0)))])])`, 3},
		{`this == 0.5`, `(.call "_==_" none [(.ident "this"), (.literal (.double 0x3fe0000000000000))])`, 2},
		{`this == b'\x00\xff'`, `(.call "_==_" none [(.ident "this"), (.literal (.bytes [0, 255]))])`, 2},
	}
	for _, test := range cases {
		t.Run(test.source, func(t *testing.T) {
			got, err := Translate(test.source, Options{Var: "x"})
			if err != nil {
				t.Fatal(err)
			}
			if got.Source == nil || got.Source.Original != test.source || got.Source.Expr != test.expression || got.Source.Depth != test.depth {
				t.Fatalf("source observation = %#v, want original %q, tree %q, depth %d", got.Source, test.source, test.expression, test.depth)
			}
		})
	}
}

// cmd/sourcecert also elaborates these proofs against the original CEL trees.
func TestCollectionAndFormatCertificates(t *testing.T) {
	for _, test := range []struct{ carrier, expression string }{
		{"Array Int32", "this.filter(x, x > 0).exists(y, y + 1 > 0)"},
		{"Array UInt32", "[this] == [[1]]"},
		{"Array Int32", "this in [this]"},
		{"Std.HashMap UInt32 String", "this[dyn(0)] == 'foo'"},
		{"Std.HashMap Int64 String", "this[dyn(0.0)] == 'foo'"},
		{"Array Int64", "this.all(forall, forall > 0)"},
		{"Std.HashMap Int32 String", "this[dyn(2147483648u)] == 'foo'"},
		{"Array UInt32", "this == [1]"},
		{"Array UInt32", "[this][0][0] == 4294967296u"},
		{"Array UInt32", "{'xs': this}.xs[0] == 4294967296u"},
		{"Array UInt32", "(true ? this : [4294967296u])[0] == 0u"},
		{"Array UInt32", "has({'xs': this}.xs)"},
		{"Std.HashMap String UInt32", "(true ? this : {'k': 0u})['k'] == 0u"},
		{"Std.HashMap UInt32 String", "this[4294967296u] == 'foo'"},
		{"String", "this.isIpPrefix(2+2, !(1/0 == 0))"},
		{"String", "this.isHostAndPort(!(1/0 == 0))"},
		{"String", "this.isIp(int(4u))"},
		{"Int64", "dyn(this) != null"},
		{"String", "null == dyn(this)"},
		{"ByteArray", "bytes(this) == this"},
		{"Bool", "this < true"},
		{"Bool", "this <= false"},
		{"String", "this > 'a'"},
		{"String", "this <= 'x'"},
		{"ByteArray", "this >= b'x'"},
		{"ByteArray", "this < b'abc'"},
		{"Cel.Duration", "this == duration('1s')"},
		{"Cel.Timestamp", "this != timestamp('1970-01-01T00:00:00Z')"},
		{"String", "double('1.5') == 1.5"},
		{"String", "-double('NaN') != 0.0"},
		{"String", "double('bad') != null"},
		{"String", "double(this) == 1.5"},
		{"String", "double(this) != null"},
		{"Array Int64", "this[dyn(0.0)] == 0"},
		{"Array Int64", "this[dyn(1u)] != 0"},
		{"Array Int64", "!(this[dyn(0.5)] == 1)"},
		{"Float", "[1, 2][dyn(this)] > 0"},
		{"UInt64", "[1, 2][dyn(this)] > 0"},
		{"Float", "double(this) > 0.0"},
		{"Array Int64", "this[dyn(0.0)] != null"},
		{"Array String", "double(this[dyn(0.0)]) > 0.0"},
	} {
		t.Run(test.expression, func(t *testing.T) {
			opts := Options{PathAttrs: PathAttrsForLeanType(test.carrier, 0)}
			translation, err := Translate(test.expression, opts)
			if err != nil {
				t.Fatal(err)
			}
			cert, err := Certify(test.expression, opts, CertificateOptions{})
			if err != nil {
				t.Fatal(err)
			}
			if cert.Var != translation.Var || cert.Predicate != translation.Lean || cert.Proof == "" ||
				*cert.Source != *translation.Source {
				t.Fatal("certificate does not describe the executable translation and original source")
			}
		})
	}
}

// A literal already has a List certificate. Its Array counterpart must
// project each container level, including non-numeric element types.
func TestArrayCertificateProjections(t *testing.T) {
	for _, tc := range []struct {
		carrier, expression string
		projections         int
		widen               string
	}{
		{"Array String", "(true ? this : ['x'])[0] == 'x'", 1, ""},
		{"Array Bool", "(true ? this : [true])[0] == true", 1, ""},
		{"Array Sample", "(true ? this : []).size() == 0", 1, ""},
		{"Array (Array Int32)", "[1] in this", 2, ".toInt64"},
		{"Array (Array UInt32)", "[1] in this", 2, ".toUInt64"},
		{"Array (Array String)", "['x'] in this", 2, ""},
		{"Array (Array Int32)", "this[0] in this", 3, ".toInt64"},
		{"Array (Array Int32)", "[] in this", 2, ".toInt64"},
		{"Array (Array Float)", "[1.0] in this", 2, ""},
		{"Array (Array Float32)", "[1.0] in this", 2, ".toFloat"},
	} {
		opts := Options{PathAttrs: PathAttrsForLeanType(tc.carrier, 0)}
		cert, err := Certify(tc.expression, opts, CertificateOptions{})
		if err != nil {
			t.Fatal(err)
		}
		if got := strings.Count(cert.Proof, "Cel.Source.Compiler.AsList.toList element"); got != tc.projections {
			t.Errorf("%s on %s: got %d Array projections, want %d", tc.expression, tc.carrier, got, tc.projections)
		}
		if tc.widen != "" && (!strings.Contains(cert.Predicate, tc.widen) || !strings.Contains(cert.Proof, tc.widen)) {
			t.Errorf("%s on %s: missing %s in predicate or certificate", tc.expression, tc.carrier, tc.widen)
		}
		if tc.expression == "[] in this" && !strings.Contains(cert.Proof, "(α := List Int64)") {
			t.Errorf("%s on %s: missing projected type of empty list", tc.expression, tc.carrier)
		}
		if tc.expression == "[1.0] in this" && (!strings.Contains(cert.Predicate, "Cel.floatEq") ||
			!slices.Contains(cert.Requirements, "Cel.Source.Compiler.Floating native")) {
			t.Errorf("%s on %s: missing IEEE equality or floating capability", tc.expression, tc.carrier)
		}
	}
}

// The membership comparison can use different numeric families. An empty
// literal gets its type from a sibling first, then from the other operand.
func TestEmptyMembershipCertificates(t *testing.T) {
	for _, tc := range []struct{ carrier, expression, annotation string }{
		{"Array Int32", "this in [[]]", "SequenceCertificate.nil (α := Int64)"},
		{"Array (Array Int32)", "this in [[[]]]", "SequenceCertificate.nil (α := Int64)"},
		{"Std.HashMap String Int32", "this in [{}]", "PairSequenceCertificate.nil (α := String) (β := Int64)"},
		{"Std.HashMap String (Array Int32)", "this in [{'k': []}]", "SequenceCertificate.nil (α := Int64)"},
		{"Array Int32", "this in [[], [1u]]", "SequenceCertificate.nil (α := UInt64)"},
	} {
		t.Run(tc.expression, func(t *testing.T) {
			cert, err := Certify(tc.expression, Options{PathAttrs: PathAttrsForLeanType(tc.carrier, 0)}, CertificateOptions{})
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(cert.Proof, tc.annotation) {
				t.Errorf("missing empty literal annotation %s", tc.annotation)
			}
		})
	}
}

// The certificate must widen the projection in its own observation law as
// well as in the generated predicate. Both theorems are checked by Lean.
func TestConditionalMapFieldCertificates(t *testing.T) {
	for _, tc := range []struct {
		domain              PathAttr
		literal, projection string
	}{
		{PathUInt32, "4294967296u", ".count.toUInt64"},
		{PathInt32, "4294967296", ".count.toInt64"},
	} {
		expr := "(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == " + tc.literal
		attrs := map[string]PathAttr{"tag": PathString, IndexElem("rows"): PathMessage, IndexElem("rows") + ".count": tc.domain}
		cert, err := Certify(expr, Options{PathAttrs: attrs}, CertificateOptions{})
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(cert.Predicate, tc.projection) || !strings.Contains(cert.Proof, "observedValue"+tc.projection) {
			t.Errorf("%s: missing %s in executable predicate or preservation certificate", expr, tc.projection)
		}
	}
}

func TestGuardedMessageFieldCertificate(t *testing.T) {
	const expr = "(false ? {this.tag: []} : {'k': this.rows})['k'][0].inner.qty == 4294967296u"
	attrs := map[string]PathAttr{
		"tag": PathString, "rows[*]": PathMessage, "rows[*].inner": PathMessage, "rows[*].inner.qty": PathUInt32,
	}
	cert, err := Certify(expr, Options{PathAttrs: attrs}, CertificateOptions{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(cert.Predicate, ".innerD.qty.toUInt64") ||
		!strings.Contains(cert.Proof, "observedValue.innerD") || !strings.Contains(cert.Proof, ".qty.toUInt64") {
		t.Errorf("%s: missing message getter or widened field in predicate or certificate", expr)
	}
}

func TestGuardedDynPresenceCertificate(t *testing.T) {
	opts := Options{
		PathAttrs: map[string]PathAttr{
			"profiles": PathArray, "profiles[*]": PathMessage,
			"profiles[*].home": PathMessageField, "profiles[*].home.city": PathString,
		},
		FieldViews: map[string]FieldView{
			"profiles[*].home": {Default: "{}"}, "profiles[*].home.city": {Default: `""`},
		},
	}
	plain, err := Translate("has(this.profiles[0].home.city)", opts)
	if err != nil {
		t.Fatal(err)
	}
	for _, expr := range []string{
		"has(dyn(this.profiles[0].home).city)",
		"has(dyn(dyn(this.profiles[0].home)).city)",
	} {
		cert, err := Certify(expr, opts, CertificateOptions{})
		if err != nil {
			t.Fatal(err)
		}
		if cert.Predicate != plain.Lean || !strings.Contains(cert.Predicate, ".home with | none => false") {
			t.Errorf("%s: expected guarded presence %s, got %s", expr, plain.Lean, cert.Predicate)
		}
		if !strings.Contains(cert.Proof, `["home"] "city"`) || !strings.Contains(cert.Proof, cert.Source.Expr) {
			t.Errorf("%s: certificate must cover the full field chain and the original dyn tree", expr)
		}
	}
	if _, err := Certify("has(dyn(this.profiles[0].home.city).name)", opts, CertificateOptions{}); err == nil {
		t.Error("accepted a field selection on a dynamic string")
	}
}

func TestGuardedFloatingFieldCertificates(t *testing.T) {
	for _, tc := range []struct {
		attr       PathAttr
		projection string
	}{
		{PathDouble, ".innerD.qty"},
		{PathFloat, ".innerD.qty.toFloat"},
	} {
		attrs := map[string]PathAttr{
			"rows[*]": PathMessage, "rows[*].inner": PathMessage, "rows[*].inner.qty": tc.attr,
		}
		for _, test := range []struct {
			expression, requirements string
		}{
			{"int(this.rows[0].inner.qty) == 0", "Cel.Source.Compiler.Floating native"},
			{"string(this.rows[0].inner.qty) == '0'", "Cel.Source.Compiler.Floating native, Cel.Source.Compiler.FloatingText native"},
		} {
			cert, err := Certify(test.expression, Options{PathAttrs: attrs}, CertificateOptions{})
			if err != nil {
				t.Fatal(err)
			}
			if got := strings.Join(cert.Requirements, ", "); got != test.requirements {
				t.Errorf("%s for %s: requirements = %q, want %q", test.expression, tc.attr.domain().proto, got, test.requirements)
			}
			if !strings.Contains(cert.Predicate, tc.projection) || !strings.Contains(cert.Proof, "observedValue"+tc.projection) {
				t.Errorf("%s: missing %s in predicate or certificate", test.expression, tc.projection)
			}
		}
	}
}
