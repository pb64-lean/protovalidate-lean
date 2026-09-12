package celtolean

import "testing"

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
