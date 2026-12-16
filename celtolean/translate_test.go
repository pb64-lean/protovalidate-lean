package celtolean

import (
	"strings"
	"testing"

	"github.com/google/cel-go/common/types"
)

func TestTranslate(t *testing.T) {
	tests := []struct {
		name     string
		cel      string
		want     string
		kind     string
		warnings int
	}{
		// -- protovalidate documentation-style constraints --------------------
		{"string_max_len", `this.size() <= 100`, `(if h : x.size < 9223372036854775808 then x.size ≤ 100 else False)`, "prop", 0},
		{"int_range", `this >= 1 && this <= 100`, `x ≥ 1 ∧ x ≤ 100`, "prop", 0},
		{"starts_with", `this.startsWith('foo')`, `x.startsWith "foo"`, "bool", 0},
		{"not_contains", `!this.contains('forbidden')`, `¬Cel.contains x "forbidden"`, "prop", 0},
		{"regex", `this.matches('^[a-z0-9]+$')`, `Cel.regexMatch x "^[a-z0-9]+$"`, "bool", 0},
		{"empty_or_email", `this == '' || this.isEmail()`, `x = "" ∨ x.isEmail`, "prop", 0},
		{"all_positive", `this.all(item, item.quantity > 0)`, `∀ item ∈ x, item.quantity > 0`, "prop", 0},
		{"enum_like_in", `this in [1, 2, 3]`, `Cel.containsBy (fun a b => a == b) x (Cel.toList #[(1 : Int64), (2 : Int64), (3 : Int64)])`, "bool", 0},
		{"global_size", `size(this) > 0`, `(if h : x.size < 9223372036854775808 then x.size > 0 else False)`, "prop", 0},
		{"presence", `has(this.tracking_number)`, `x.has_tracking_number`, "bool", 0},
		{"presence_nested", `has(this.a.b)`, `x.aD.has_b`, "bool", 0},
		{"presence_deep", `has(this.a.b.c)`, `x.aD.bD.has_c`, "bool", 0},
		{"cents", `(this.price % 100) == 0`, `(if h : Cel.modOk x.price 100 then x.price % 100 = 0 else False)`, "prop", 0},
		{"float_range", `this.discount >= 0.0 && this.discount <= 1.0`, `(if h : Cel.floatOrderOk x.discount (Float.ofBits 0x0000000000000000) then x.discount ≥ (Float.ofBits 0x0000000000000000) else False) ∧ (if h_1 : Cel.floatOrderOk x.discount (Float.ofBits 0x3ff0000000000000) then x.discount ≤ (Float.ofBits 0x3ff0000000000000) else False)`, "prop", 0},
		{"field_compare", `this.end_time > this.start_time`, `x.end_time > x.start_time`, "prop", 0},

		// -- ternary folding ---------------------------------------------------
		{"implication", `this.state == 'DELIVERED' ? has(this.tracking) : true`,
			`x.state = "DELIVERED" → x.has_tracking`, "prop", 0},
		{"implication_neq", `this.enabled == true ? this.url != '' : true`,
			`x.enabled = true → x.url ≠ ""`, "prop", 0},
		{"ternary_and", `this.a > 0 ? this.b > 0 : false`, `x.a > 0 ∧ x.b > 0`, "prop", 0},
		{"ternary_or", `this.a > 0 ? true : this.b > 0`, `x.a > 0 ∨ x.b > 0`, "prop", 0},
		{"ternary_nested", `this.a > 0 ? this.b > 0 : this.c > 0`,
			`if x.a > 0 then x.b > 0 else x.c > 0`, "prop", 0},

		// -- literals ----------------------------------------------------------
		{"uint_literal", `this != 0u`, `x ≠ 0`, "prop", 0},
		{"hex_literal", `this == 0x7B`, `x = 123`, "prop", 0},
		{"neg_bounds", `-1 <= this && this <= 1`, `-1 ≤ x ∧ x ≤ 1`, "prop", 0},
		{"neg_float", `this >= -90.0 && this <= 90.0`, `(if h : Cel.floatOrderOk x (Float.ofBits 0xc056800000000000) then x ≥ (Float.ofBits 0xc056800000000000) else False) ∧ (if h_1 : Cel.floatOrderOk x (Float.ofBits 0x4056800000000000) then x ≤ (Float.ofBits 0x4056800000000000) else False)`, "prop", 0},
		{"float_int_valued", `this < 1.5e3`, `(if h : Cel.floatOrderOk x (Float.ofBits 0x4097700000000000) then x < (Float.ofBits 0x4097700000000000) else False)`, "prop", 0},
		{"float_small", `this < 1e-5`, `(if h : Cel.floatOrderOk x (Float.ofBits 0x3ee4f8b588e368f1) then x < (Float.ofBits 0x3ee4f8b588e368f1) else False)`, "prop", 0},
		{"string_escapes", "this.contains(\"say \\\"hi\\\"\\n\")", `Cel.contains x "say \"hi\"\n"`, "bool", 0},
		{"string_unicode", `this.contains('é')`, `Cel.contains x "é"`, "bool", 0},
		{"bytes_text", `this == b'foo'`, `x = ByteArray.mk #[0x66, 0x6f, 0x6f]`, "prop", 0},
		{"bytes_raw", `this == b'\xff\x00'`, `x = ByteArray.mk #[0xff, 0x00]`, "prop", 0},
		{"null_compare", `this != null`, `x ≠ none`, "prop", 0},
		{"bool_field_eq", `this.a == this.b`, `x.a = x.b`, "prop", 0},

		// -- operators and precedence -------------------------------------------
		{"prec_and_or", `this.a || this.b && this.c`, `x.a ∨ x.b ∧ x.c`, "prop", 0},
		{"prec_paren_or", `(this.a || this.b) && this.c`, `(x.a ∨ x.b) ∧ x.c`, "prop", 0},
		{"chain_and", `this.a && this.b && this.c`, `x.a ∧ x.b ∧ x.c`, "prop", 0},
		{"not_eq", `!(this == '')`, `¬x = ""`, "prop", 0},
		{"not_and", `!(this.a && this.b)`, `¬(x.a ∧ x.b)`, "prop", 0},
		{"arith", `this * 2 + 1 <= 100`,
			`(if h : Cel.mulOk x 2 then if h_1 : Cel.addOk (x * 2) 1 then x * 2 + 1 ≤ 100 else False else False)`, "prop", 0},
		{"arith_assoc", `this - (this / 2) * 2 == this % 2`,
			`(if h : Cel.divOk x 2 then if h_1 : Cel.mulOk (x / 2) 2 then if h_2 : Cel.subOk x (x / 2 * 2) then if h_3 : Cel.modOk x 2 then x - x / 2 * 2 = x % 2 else False else False else False else False)`, "prop", 0},
		{"sub_reassoc", `this - (this - 1) == 1`,
			`(if h : Cel.subOk x 1 then if h_1 : Cel.subOk x (x - 1) then x - (x - 1) = 1 else False else False)`, "prop", 0},
		{"concat", `this + '!' == 'hi!'`, `x + "!" = "hi!"`, "prop", 0},
		{"index", `this[0] > 5`, `(if h : (x[0]?).isSome then (x[0]?).get h > 5 else False)`, "prop", 0},
		{"map_key_in", `'k' in this.labels`, `Cel.containsBy (fun a b => a == b) "k" (Cel.toList x.labels)`, "bool", 0},
		{"map_index", `this.labels['env'] == 'prod'`,
			`(if h : (x.labels["env"]?).isSome then (x.labels["env"]?).get h = "prod" else False)`, "prop", 0},
		{"standalone_uint_map_index", `this[1u] == 'ok'`,
			`(if h : (x[(1 : UInt64)]?).isSome then (x[(1 : UInt64)]?).get h = "ok" else False)`, "prop", 0},

		// -- macros --------------------------------------------------------------
		{"exists", `this.exists(v, v in [1, 2])`, `∃ v ∈ x, Cel.containsBy (fun a b => a == b) v (Cel.toList #[(1 : Int64), (2 : Int64)])`, "prop", 0},
		{"exists_one", `this.exists_one(i, i > 0)`, `x.countP (fun i => decide (i > 0)) = 1`, "prop", 0},
		{"forall_keyword", `this.all(forall, forall > 0)`, `∀ «forall» ∈ x, «forall» > 0`, "prop", 0},
		{"nested_all", `this.all(a, a.all(b, b > 0))`, `∀ a ∈ x, ∀ b ∈ a, b > 0`, "prop", 0},
		{"map_macro_eq", `this.map(v, v * 2) == [2, 4]`,
			`(if h_1 : (∀ v ∈ x, Cel.mulOk v 2) then x.map (fun v => v * 2) = #[(2 : Int64), (4 : Int64)] else False)`, "prop", 0},
		{"map_filter_macro", `this.map(v, v > 0, v * 2).size() > 0`,
			`(if h_1 : (∀ v ∈ x, decide (v > 0) → Cel.mulOk v 2) then if h_2 : ((x.filter (fun v => decide (v > 0))).map (fun v => v * 2)).size < 9223372036854775808 then ((x.filter (fun v => decide (v > 0))).map (fun v => v * 2)).size > 0 else False else False)`, "prop", 0},
		{"filter_size", `this.filter(i, i > 0).size() == this.size()`,
			`(if h : (x.filter (fun i => decide (i > 0))).size < 9223372036854775808 then if h_1 : x.size < 9223372036854775808 then (x.filter (fun i => decide (i > 0))).size = x.size else False else False)`, "prop", 0},
		{"map_then_exists", `this.map(s, s.size()).exists(n, n > 10)`,
			`(if h_1 : (∀ s ∈ x, s.size < 9223372036854775808) then let elements := x.map (fun s => Int64.ofNat s.size); ∃ n ∈ elements, n > 10 else False)`, "prop", 0},
		{"all_over_bool_atom", `this.all(s, s.startsWith('a'))`, `∀ s ∈ x, s.startsWith "a"`, "prop", 0},

		// -- protovalidate extension functions -------------------------------------
		{"unique", `this.unique()`, `Cel.uniqueBy (fun a b => a == b) (Cel.toList x)`, "prop", 0},
		{"is_nan", `this.isNan() || this >= 0.0`, `x.isNaN ∨ (if h : Cel.floatOrderOk x (Float.ofBits 0x0000000000000000) then x ≥ (Float.ofBits 0x0000000000000000) else False)`, "prop", 0},
		{"is_inf_sign", `!this.isInf(1)`, `¬x.isInfSign 1`, "prop", 0},
		{"is_inf_conditional", `this.isInf(true ? 1 : -1)`, `x.isInfSign (if True then (1 : Int64) else (-1 : Int64)).toInt`, "bool", 0},
		{"is_ip_v4", `this.isIp(4)`, `x.isIp 4`, "bool", 0},
		{"is_ip_conditional", `this.isIp(true ? 4 : 6)`, `x.isIp (if True then (4 : Int64) else (6 : Int64)).toInt`, "bool", 0},
		{"is_ip_computed", `this.isIp(2 + 2)`, `x.isIp ((2 : Int64) + (2 : Int64)).toInt`, "bool", 0},
		{"is_ip_prefix_strict", `this.isIpPrefix(true)`, `x.isIpPrefix (strict := true)`, "bool", 0},
		{"is_ip_prefix_full", `this.isIpPrefix(4, true)`, `x.isIpPrefix 4 true`, "bool", 0},
		{"is_ip_prefix_conditional", `this.isIpPrefix(true ? 4 : 6)`, `x.isIpPrefix (if True then (4 : Int64) else (6 : Int64)).toInt`, "bool", 0},
		{"is_ip_prefix_computed_strict", `this.isIpPrefix(2 + 2, true)`, `x.isIpPrefix ((2 : Int64) + (2 : Int64)).toInt true`, "bool", 0},
		{"host_and_port", `this.isHostAndPort(true)`, `x.isHostAndPort true`, "bool", 0},
		{"hostname", `this.isHostname()`, `x.isHostname`, "bool", 0},

		// -- conversions and misc ----------------------------------------------------
		{"to_int", `int(this) < 100`, `(if h : Cel.toIntOk x then Cel.toInt x < 100 else False)`, "prop", 0},
		{"to_string", `string(this.id) == 'a'`, `(if h : Cel.toStringOk x.id then Cel.toString x.id = "a" else False)`, "prop", 0},
		{"string_lt", `this < 'zzz'`, `x < "zzz"`, "prop", 0},
		{"dyn_passthrough", `dyn(this) == 1`, `x = 1`, "prop", 0},
		{"timestamp_folded", `this < timestamp('2030-01-01T00:00:00Z')`,
			`x < Cel.Timestamp.mk 1893456000 0`, "prop", 0},
		{"timestamp_pre_epoch", `this < timestamp('1969-12-31T23:59:59.5Z')`,
			`x < Cel.Timestamp.mk (-1) 500000000`, "prop", 0},
		{"duration_folded", `duration('1h') > duration('30m')`,
			`Cel.Duration.mk 3600 0 > Cel.Duration.mk 1800 0`, "prop", 0},
		{"duration_negative", `this <= duration('-1.5s')`,
			`x ≤ Cel.Duration.mk (-1) (-500000000)`, "prop", 0},
		{"bound_now", `this.all(now, now > 0)`, `∀ now ∈ x, now > 0`, "prop", 0},
		{"presence_or", `has(this.a) || has(this.b)`, `x.has_a ∨ x.has_b`, "prop", 0},
		{"map_literal", `this in {'a': 1, 'b': 2}`,
			`Cel.containsBy (fun a b => a == b) x (Cel.toList (Std.HashMap.ofList [("a", (1 : Int64)), ("b", (2 : Int64))]))`, "bool", 0},
		{"keyword_fields", `this.end > this.from`, `x.«end» > x.«from»`, "prop", 0},
		{"deep_chain", `this.a.b.c == 1`, `x.aD.bD.c = 1`, "prop", 0},
		{"deep_final_message", `this.a.b != null`, `x.aD.b ≠ none`, "prop", 0},
		{"deep_then_index", `this.a.items[0].c > 0`,
			`(if h : (x.aD.items[0]?).isSome then ((x.aD.items[0]?).get h).c > 0 else False)`, "prop", 0},
		{"deep_then_macro", `this.a.tags.all(t, t.size() > 0)`, `∀ t ∈ x.aD.tags, (if h : t.size < 9223372036854775808 then t.size > 0 else False)`, "prop", 0},
		{"free_ident", `min_len <= this.size()`, `(if h : x.size < 9223372036854775808 then min_len ≤ x.size else False)`, "prop", 1},

		// -- CEL error semantics: guarded indexing and arithmetic ---------------
		// An out-of-range index / overflow errors in CEL, and an erroring rule
		// is not satisfied: the guarded dite is False exactly then.
		{"index_negated", `!(this[0] > 5)`,
			`(if h : (x[0]?).isSome then ¬(x[0]?).get h > 5 else False)`, "prop", 0},
		{"index_conjunct", `this[0] > 5 && this.size() == 1`,
			`(if h : (x[0]?).isSome then (x[0]?).get h > 5 else False) ∧ (if h_1 : x.size < 9223372036854775808 then x.size = 1 else False)`, "prop", 0},
		{"index_disjunct_absorbs", `this[0] > 5 || true`,
			`(if h : (x[0]?).isSome then (x[0]?).get h > 5 else False) ∨ True`, "prop", 0},
		{"index_not_conjunction_absorbs", `!(this[0] > 5 && this.size() == 1)`,
			`(if h : (x[0]?).isSome then ¬(x[0]?).get h > 5 else False) ∨ (if h_1 : x.size < 9223372036854775808 then ¬x.size = 1 else False)`, "prop", 0},
		{"index_in_implication_condition", `this[0] > 5 ? this.size() == 1 : true`,
			`(if h : (x[0]?).isSome then (x[0]?).get h > 5 else False) ∧ (if h_1 : x.size < 9223372036854775808 then x.size = 1 else False) ∨ (if h : (x[0]?).isSome then ¬(x[0]?).get h > 5 else False) ∧ True`, "prop", 0},
		{"index_in_implication_branch", `this.size() == 1 ? this[0] > 5 : true`,
			`(if h : x.size < 9223372036854775808 then x.size = 1 else False) ∧ (if h_1 : (x[0]?).isSome then (x[0]?).get h_1 > 5 else False) ∨ (if h : x.size < 9223372036854775808 then ¬x.size = 1 else False) ∧ True`, "prop", 0},
		{"nested_index", `this[this[0]] == 1`,
			`(if h : (x[0]?).isSome then if h_1 : (x[(x[0]?).get h]?).isSome then (x[(x[0]?).get h]?).get h_1 = 1 else False else False)`,
			"prop", 0},
		{"all_body_index", `this.all(i, this[0] <= i)`,
			`∀ i ∈ x, (if h : (x[0]?).isSome then (x[0]?).get h ≤ i else False)`, "prop", 0},
		{"index_in_negated_all", `!this.all(v, this[0] < v)`,
			`∃ v ∈ x, (if h : (x[0]?).isSome then ¬(x[0]?).get h < v else False)`, "prop", 0},
		{"neg_literal", `this < -1 + 2`, `x < (-1 : Int64) + (2 : Int64)`, "prop", 0},
		{"uint_sub_guarded", `this - 1u >= 0u`,
			`(if h : Cel.subOk x 1 then x - 1 ≥ 0 else False)`, "prop", 0},
		{"size_arith_guarded", `this.size() - 1 <= 10`,
			`(if h : x.size < 9223372036854775808 then if h_1 : Cel.subOk (Int64.ofNat x.size) 1 then Int64.ofNat x.size - 1 ≤ 10 else False else False)`, "prop", 0},
		{"concat_unguarded", `this + 'a' + 'b' == 'ab'`, `x + "a" + "b" = "ab"`, "prop", 0},
		{"list_concat_unguarded", `this + [1] == [2, 1]`, `x + #[(1 : Int64)] = #[(2 : Int64), (1 : Int64)]`, "prop", 0},
		{"const_arith_folds", `this == 2 + 3 * 4`, `x = (2 : Int64) + (3 : Int64) * (4 : Int64)`, "prop", 0},
		{"time_arith_guarded", `timestamp('2030-01-01T00:00:00Z') - this <= duration('24h')`,
			`(if h : Cel.subOk (Cel.Timestamp.mk 1893456000 0) x then Cel.Timestamp.mk 1893456000 0 - x ≤ Cel.Duration.mk 86400 0 else False)`, "prop", 0},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := Translate(tt.cel, Options{})
			if err != nil {
				t.Fatalf("Translate(%q) error: %v", tt.cel, err)
			}
			if got.Lean != tt.want {
				t.Errorf("Translate(%q)\n  got:  %s\n  want: %s", tt.cel, got.Lean, tt.want)
			}
			if got.Kind != tt.kind {
				t.Errorf("Translate(%q) kind = %s, want %s", tt.cel, got.Kind, tt.kind)
			}
			if len(got.Warnings) != tt.warnings {
				t.Errorf("Translate(%q) warnings = %v, want %d", tt.cel, got.Warnings, tt.warnings)
			}
		})
	}
}

// The binder for `this` must dodge identifiers used in the expression, so a
// comprehension variable named like the binder cannot capture references to
// `this` in the body.
func TestVarCollision(t *testing.T) {
	got, err := Translate(`this.all(x, x < this.size())`, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if got.Var != "x_1" {
		t.Errorf("Var = %q, want x_1", got.Var)
	}
	if want := `∀ x ∈ x_1, (if h : x_1.size < 9223372036854775808 then x < x_1.size else False)`; got.Lean != want {
		t.Errorf("got %s, want %s", got.Lean, want)
	}
}

func TestFreeIdentsExcludesThisAndComprehensionBinders(t *testing.T) {
	got, err := FreeIdents(`this.roles.exists(role, role == wanted) && now == now`)
	if err != nil {
		t.Fatal(err)
	}
	if got["this"] || got["role"] {
		t.Fatalf("bound identifiers leaked into free set: %v", got)
	}
	if !got["wanted"] || !got["now"] || len(got) != 2 {
		t.Fatalf("free identifiers = %v, want wanted and now", got)
	}
}

func TestCertificateRequiresExplicitClock(t *testing.T) {
	const src = `now < timestamp("2000-01-01T00:00:00Z")`
	if _, err := Certify(src, Options{}, CertificateOptions{}); err == nil || !strings.Contains(err.Error(), "explicit evaluation timestamp") {
		t.Fatalf("Certify without a clock: %v", err)
	}
	got, err := Certify(src, Options{}, CertificateOptions{EvaluationTimestamp: "evaluationTime"})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.HasPrefix(got.Predicate, "evaluationTime < ") ||
		!strings.Contains(got.Proof, "Cel.Source.Compiler.now native evaluationTime ") ||
		!strings.Contains(strings.Join(got.Requirements, "\n"), "Cel.Source.Compiler.Clock native evaluationTime") {
		t.Fatalf("certificate lacks an explicit clock: %s, %v", got.Predicate, got.Requirements)
	}
}

func TestComprehensionAvoidsCapture(t *testing.T) {
	opts := Options{
		ThisFields: map[string]ThisField{
			"principal": {Text: "principal.toBase"}, "request": {Text: "request.toBase"},
			"flag": {Text: "settings.enabled", Has: "(state.flag.isSome)"},
		},
		PathFields: map[string]ThisField{
			"request.id":       {Text: "request.toBase.id"},
			"request.optional": {Text: "(ctx.value.getD 0)", Has: "presence.isSome"},
			"request.items":    {Text: "request.toBase.items"},
		},
	}
	for _, tt := range []struct{ cel, want string }{
		{`this.request.items.exists_one(request, request.id == this.request.id)`,
			`request.toBase.items.countP (fun request_1 => decide (request_1.id = request.toBase.id)) = 1`},
		{`this.request.items.all(principal, principal.id != this.principal.id)`,
			`∀ principal_1 ∈ request.toBase.items, principal_1.id ≠ principal.toBase.id`},
		{`this.request.items.map(this, this.id).exists(rules, rules == this.request.id)`,
			`let elements := request.toBase.items.map (fun this_1 => this_1.id); ∃ rules_1 ∈ elements, rules_1 = request.toBase.id`},
		{`this.request.items.all(v, v.tags.exists(v, v == 2))`,
			`∀ v ∈ request.toBase.items, ∃ v_1 ∈ v.tags, v_1 = 2`},
		{`this.request.items.filter(ctx, ctx.id == this.request.optional)`,
			`request.toBase.items.filter (fun ctx_1 => decide (ctx_1.id = (ctx.value.getD 0)))`},
		{`this.request.items.existsOne(presence, has(this.request.optional))`,
			`request.toBase.items.countP (fun presence_1 => presence.isSome) = 1`},
		{`this.request.items.exists(state, has(this.flag))`,
			`∃ state_1 ∈ request.toBase.items, (state.flag.isSome)`},
		{`this.request.items.all(request, request.tags.exists(request_1, request_1 == request.id))`,
			`∀ request_2 ∈ request.toBase.items, ∃ request_1 ∈ request_2.tags, request_1 = request_2.id`},
		{`[true].all(False, false && False)`, `let elements := #[true]; ∀ False_1 ∈ elements, False ∧ False_1`},
	} {
		got, err := Translate(tt.cel, opts)
		if err != nil {
			t.Fatalf("Translate(%q): %v", tt.cel, err)
		}
		if got.Lean != tt.want {
			t.Errorf("Translate(%q) = %s, want %s", tt.cel, got.Lean, tt.want)
		}
	}
}

func TestFieldViewDefaultAvoidsCapture(t *testing.T) {
	for binder, fallback := range map[string]string{
		"default":  "_root_.Inhabited.default",
		"fallback": "fallback",
	} {
		opts := Options{
			PathAttrs:  map[string]PathAttr{"": PathArray, "[]": PathMessage, "[].data": PathBytes},
			FieldViews: map[string]FieldView{"[].data": {Default: fallback}},
		}
		src := "this.all(" + binder + ", " + binder + ".data == b'')"
		cert, err := Certify(src, opts, CertificateOptions{})
		if err != nil {
			t.Fatal(err)
		}
		want := "∀ " + binder + "_1 ∈ x, (" + binder + "_1.data.getD " + fallback + ") = ByteArray.mk #[]"
		if cert.Predicate != want || !strings.Contains(cert.Proof, ".data.getD "+fallback+")") {
			t.Errorf("%s: expected %s in the predicate and the same fallback in the proof, got %s", src, want, cert.Predicate)
		}
	}
}

func TestBooleanCollectionDefinedness(t *testing.T) {
	opts := Options{
		ThisFields: map[string]ThisField{"request": {Text: "request"}},
		PathAttrs:  map[string]PathAttr{"request.id": PathUInt64, "request.items[]": PathUInt64},
	}
	for _, tt := range []struct{ cel, guard string }{
		{`[!(1u / this.request.id == 1u)].size() == 1`, "Cel.divOk 1 request.id"},
		{`{'key': !(1u / this.request.id == 1u)}.size() == 1`, "Cel.divOk 1 request.id"},
		{`{!(1u / this.request.id == 1u): 'key'}.size() == 1`, "Cel.divOk 1 request.id"},
		{`this.request.items.map(v, !(1u / v == 1u)).size() == 1`, "∀ v ∈ request.items, ((if h : Cel.divOk 1 v"},
		{`this.request.items.map(v, v != 0u, !(1u / v == 1u)).size() == 1`, "∀ v ∈ request.items, decide (v ≠ 0) → ((if h : Cel.divOk 1 v"},
	} {
		got, err := Translate(tt.cel, opts)
		if err != nil {
			t.Fatalf("Translate(%q): %v", tt.cel, err)
		}
		beforeSize, _, ok := strings.Cut(got.Lean, ".size")
		if !ok || !strings.Contains(beforeSize, tt.guard) || !strings.Contains(beforeSize, "else False) ∨ (if h : Cel.divOk") ||
			!strings.Contains(beforeSize, "decide (if h : Cel.divOk") {
			t.Errorf("Translate(%q) lost Boolean definedness: %s", tt.cel, got.Lean)
		}
	}
}

// A dotted Var is a fixed projection: `this` substitutes verbatim, and
// comprehension variables that would capture its root get renamed.
func TestDottedVar(t *testing.T) {
	got, err := Translate(`this.size() <= 10 && this.startsWith('a')`, Options{Var: "b.name"})
	if err != nil {
		t.Fatal(err)
	}
	if want := `(if h : b.name.size < 9223372036854775808 then b.name.size ≤ 10 else False) ∧ b.name.startsWith "a"`; got.Lean != want {
		t.Errorf("got %s, want %s", got.Lean, want)
	}

	got, err = Translate(`this.all(b, b < b.size())`, Options{Var: "b.items"})
	if err != nil {
		t.Fatal(err)
	}
	// The CEL variable b shadows every b inside the body (CEL scoping), so the
	// renamed binder must be used for body references too — and the fixed
	// substitution b.items must stay untouched.
	if want := `∀ b_1 ∈ b.items, (if h : b_1.size < 9223372036854775808 then b_1 < b_1.size else False)`; got.Lean != want {
		t.Errorf("got %s, want %s", got.Lean, want)
	}
}

// ThisFields mode states message-level rules over structure field bindings.
func TestThisFieldsMode(t *testing.T) {
	fields := map[string]ThisField{
		"age":      {Text: "age.val", Has: "age.val != 0"},
		"email":    {Text: "email", Has: "!email.isEmpty"},
		"tracking": {Text: "tracking", Has: "tracking.isSome"},
		"items":    {Text: "items", Has: "!items.isEmpty"},
		"payer":    {Text: "payer", Has: "payer.any (· matches .customer_id _)"},
	}
	tests := []struct {
		cel  string
		want string
	}{
		{`this.age >= 18 || this.email == ''`, `age.val ≥ 18 ∨ email = ""`},
		{`has(this.tracking) ? this.age > 0 : true`, `tracking.isSome → age.val > 0`},
		{`this.items.all(i, i > 0)`, `∀ i ∈ items, i > 0`},
		// deep paths: the head is the mapped base-typed view; intermediate
		// hops use the base codegen's value-or-default getters.
		{`this.items.a.b > 0`, `items.aD.b > 0`},
		{`has(this.email) && has(this.items)`, `!email.isEmpty ∧ !items.isEmpty`},
		{`has(this.payer) || has(this.age)`, `(payer.any (· matches .customer_id _)) ∨ (age.val != 0)`},
	}
	for _, tt := range tests {
		got, err := Translate(tt.cel, Options{ThisFields: fields})
		if err != nil {
			t.Fatalf("Translate(%q): %v", tt.cel, err)
		}
		if got.Lean != tt.want {
			t.Errorf("Translate(%q)\n  got:  %s\n  want: %s", tt.cel, got.Lean, tt.want)
		}
	}

	if _, err := Translate(`this.missing > 0`, Options{ThisFields: fields}); err == nil {
		t.Error("expected error for unmapped field")
	}
	if _, err := Translate(`size(this) > 0`, Options{ThisFields: fields}); err == nil {
		t.Error("expected error for bare `this` in message-field mode")
	}
}

func TestPathFieldsOverrideNestedValueAndPresenceViews(t *testing.T) {
	got, err := Translate(
		`this.request.optional_id == 7u && has(this.request.email_to) && this.request.email_to.endsWith('@example.com')`,
		Options{
			ThisFields: map[string]ThisField{"request": {Text: "request"}},
			PathFields: map[string]ThisField{
				"request.optional_id": {Text: "(request.optional_id.getD 0)", Has: "request.optional_id.isSome"},
				"request.email_to": {
					Text: `(match request.contact with | some (.email_to value) => value | _ => "")`,
					Has:  "request.contact.any (· matches .email_to _)",
				},
			},
		})
	if err != nil {
		t.Fatal(err)
	}
	want := `(request.optional_id.getD 0) = 7 ∧ (request.contact.any (· matches .email_to _)) ∧ (match request.contact with | some (.email_to value) => value | _ => "").endsWith "@example.com"`
	if got.Lean != want {
		t.Fatalf("got %s\nwant %s", got.Lean, want)
	}
}

func TestSelectUsesDistinguishesContainerPresenceFromValue(t *testing.T) {
	uses, err := SelectUses(`this.request.items.all(i, has(i.optional_a) && i.optional_b == 1u)`)
	if err != nil {
		t.Fatal(err)
	}
	if got := uses[`request.items[].optional_a`]; !got.Presence || got.Value {
		t.Fatalf("optional_a use = %+v, want presence-only", got)
	}
	if got := uses[`request.items[].optional_b`]; !got.Value || got.Presence {
		t.Fatalf("optional_b use = %+v, want value-only", got)
	}
}

func TestCustomVar(t *testing.T) {
	got, err := Translate(`this.size() <= 10`, Options{Var: "s"})
	if err != nil {
		t.Fatal(err)
	}
	if want := `(if h : s.size < 9223372036854775808 then s.size ≤ 10 else False)`; got.Lean != want {
		t.Errorf("got %s, want %s", got.Lean, want)
	}
}

// Path attributes: proto-descriptor knowledge routed in by the plugin.
func TestPathAttrs(t *testing.T) {
	attrs := map[string]PathAttr{
		"":              PathEnumInt, // used only by the enum rows below
		"tier":          PathEnumInt,
		"featured.tier": PathEnumInt,
		"labels":        PathMapSelect,
		"labels[]":      PathString,
	}
	tests := []struct {
		cel  string
		want string
	}{
		{`this == 2`, `x.toInt32 = 2`},
		{`this.tier == 2 || this.tier == this.featured.tier`,
			`tier.toInt32 = 2 ∨ tier.toInt32 = (Order.featuredD featured).tier.toInt32`},
		{`this.labels.env == 'prod'`,
			`(if h : (labels["env"]?).isSome then (labels["env"]?).get h = "prod" else False)`},
		{`has(this.labels.env) ? this.tier == 1 : true`, `(labels["env"]?).isSome → tier.toInt32 = 1`},
	}
	fields := map[string]ThisField{
		"tier":     {Text: "tier"},
		"featured": {Text: "(Order.featuredD featured)"},
		"labels":   {Text: "labels"},
		"size":     {},
	}
	for _, tt := range tests {
		var opts Options
		if strings.Contains(tt.cel, "this.") {
			opts = Options{ThisFields: fields, PathAttrs: attrs}
		} else {
			opts = Options{PathAttrs: attrs}
		}
		got, err := Translate(tt.cel, opts)
		if err != nil {
			t.Fatalf("Translate(%q): %v", tt.cel, err)
		}
		if got.Lean != tt.want {
			t.Errorf("Translate(%q)\n  got:  %s\n  want: %s", tt.cel, got.Lean, tt.want)
		}
	}
}

// Container descents: a comprehension binder and an indexed value carry the
// element type of what they came from, so the enum integer view and the
// numeric domains reach inside all/exists/map/filter bodies and index sites.
func TestContainerElementAttrs(t *testing.T) {
	tests := []struct {
		name  string
		attrs map[string]PathAttr
		cel   string
		want  string
	}{
		{"computed_membership", map[string]PathAttr{"": PathInt32},
			`this in [1 - 2]`, `Cel.containsBy (fun a b => a.toInt64 == b) x (Cel.toList #[(1 : Int64) - (2 : Int64)])`},
		{"computed_key", map[string]PathAttr{"": PathInt32},
			`this in {1 - 2: true}`, `Cel.containsBy (fun a b => a.toInt64 == b) x (Cel.toList (Std.HashMap.ofList [((1 : Int64) - (2 : Int64), true)]))`},
		{"uint32_no_wrap", map[string]PathAttr{"[]": PathUInt32},
			`this == [4294967296u]`, `x.map (fun v => v.toUInt64) = #[(4294967296 : UInt64)]`},
		{"int32_no_wrap_high", map[string]PathAttr{"[]": PathInt32},
			`this == [2147483648]`, `x.map (fun v => v.toInt64) = #[(2147483648 : Int64)]`},
		{"int32_no_wrap_low", map[string]PathAttr{"[]": PathInt32},
			`this == [-2147483649]`, `x.map (fun v => v.toInt64) = #[(-2147483649 : Int64)]`},
		{"int32_reverse_ne", map[string]PathAttr{"items[]": PathInt32},
			`[1 - 2] != this.items`, `#[(1 : Int64) - (2 : Int64)] ≠ x.items.map (fun v => v.toInt64)`},
		{"uint32_concat", map[string]PathAttr{"[]": PathUInt32},
			`this + [4294967296u] == [0u]`, `x.map (fun v => v.toUInt64) + #[(4294967296 : UInt64)] = #[(0 : UInt64)]`},
		{"enum_binder", map[string]PathAttr{"[]": PathEnumInt},
			`this.all(v, v == 2)`, `∀ v ∈ x, v.toInt32 = 2`},
		{"enum_index", map[string]PathAttr{"[*]": PathEnumInt},
			`this[0] == 2`,
			`(if h : (x[0]?).isSome then ((x[0]?).get h).toInt32 = 2 else False)`},
		{"enum_binder_field", map[string]PathAttr{"[].tier": PathEnumInt},
			`this.exists(o, o.tier == 1)`, `∃ o ∈ x, o.tier.toInt32 = 1`},
		// 32-bit elements widen to CEL's arithmetic width, exactly as a
		// 32-bit field does.
		{"widen_binder", map[string]PathAttr{"[]": PathInt32},
			`this.all(v, v * 100 > 0)`,
			`∀ v ∈ x, (if h : Cel.mulOk v.toInt64 100 then v.toInt64 * 100 > 0 else False)`},
		// Nested containers compose: this[].lots[].
		{"nested_binder", map[string]PathAttr{"[].lots[]": PathEnumInt},
			`this.all(o, o.lots.all(n, n == 3))`, `∀ o ∈ x, ∀ n ∈ o.lots, n.toInt32 = 3`},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := Translate(tt.cel, Options{PathAttrs: tt.attrs})
			if err != nil {
				t.Fatalf("Translate(%q): %v", tt.cel, err)
			}
			if got.Lean != tt.want {
				t.Errorf("Translate(%q)\n  got:  %s\n  want: %s", tt.cel, got.Lean, tt.want)
			}
		})
	}
}

func TestBooleanPaths(t *testing.T) {
	opts := Options{PathAttrs: map[string]PathAttr{"": PathMessage, "enabled": PathBool, "disabled": PathBool, "flags[]": PathBool}}
	for _, test := range []struct{ cel, want, kind string }{
		{"this", "x", "bool"},
		{"this.enabled", "x.enabled", "bool"},
		{"!this.disabled", "¬x.disabled", "prop"},
		{"!this.enabled == this.disabled", "¬x.enabled ↔ x.disabled", "prop"},
		{"this.enabled ? this.disabled : this.enabled", "if x.enabled then x.disabled else x.enabled", "bool"},
		{"this.flags.all(flag, flag)", "∀ flag ∈ x.flags, flag", "prop"},
	} {
		input := opts
		if test.cel == "this" {
			input = Options{PathAttrs: map[string]PathAttr{"": PathBool}}
		}
		got, err := Translate(test.cel, input)
		if err != nil {
			t.Fatalf("Translate(%q): %v", test.cel, err)
		}
		if got.Lean != test.want || got.Kind != test.kind {
			t.Errorf("Translate(%q) = %s (%s), want %s (%s)", test.cel, got.Lean, got.Kind, test.want, test.kind)
		}
	}
}

func TestFieldSelectionReceivers(t *testing.T) {
	for _, tc := range []struct{ typ, expr string }{
		{"String", "dyn([this]).foo != null"},
		{"String", "[this].foo"},
		{"String", "dyn(this).foo"},
		{"String", "has(dyn([this]).foo)"},
		{"String", "dyn(this.size()).foo"},
		{"String", "dyn(1).foo"},
		{"String", "dyn(duration('1s')).seconds"},
		{"Bool", "this.foo"},
		{"Array String", "this.foo"},
		{"List String", "dyn(this).foo"},
		{"String", "dyn({1: this}).foo != null"},
		{"Std.HashMap UInt32 String", "this.foo == 'x'"},
		{"Std.HashMap Bool String", "has(dyn(this).foo)"},
		{"Std.HashMap String String", "this.foo.bar"},
	} {
		got, err := Translate(tc.expr, Options{PathAttrs: PathAttrsForLeanType(tc.typ, 0)})
		if got != nil || err == nil || !strings.Contains(err.Error(), "field selection") {
			t.Errorf("Translate(%q) on %s = %v, %v, want a field selection error", tc.expr, tc.typ, got, err)
		}
	}
	opts := Options{PathAttrs: map[string]PathAttr{"": PathMessage, "name": PathString}}
	for _, expr := range []string{"dyn(this).name == 'x'", "dyn({'foo': this}).foo.name == 'x'", "has(dyn({'foo': this}).foo)"} {
		if _, err := Translate(expr, opts); err != nil {
			t.Errorf("Translate(%q): %v", expr, err)
		}
	}
}

func TestMapKeyTypes(t *testing.T) {
	opts := Options{PathAttrs: PathAttrsForLeanType("Sample", 0)}
	reject := func(expr string) {
		t.Helper()
		got, err := Translate(expr, opts)
		if got != nil || err == nil || !strings.Contains(err.Error(), "map key") {
			t.Errorf("Translate(%q) = %v, %v, want a map key error", expr, got, err)
		}
	}
	reject("{b'x': 1}")
	for _, key := range []string{
		"b'x'", "1.0", "[1]", "{'x': 1}", "duration('1s')",
		"timestamp('1970-01-01T00:00:00Z')", "this", "null",
	} {
		reject("dyn({dyn(" + key + "): 1}) != null")
		reject("dyn(dyn(" + key + ") in {'a': 1}) != null")
	}
	reject("dyn(true) in {'a': 1}")
	reject("dyn('a') in {1: true}")
	reject("dyn(1.0) in {1: true}")
	reject("dyn(1) in {false: 'x'}")
	reject("dyn(1u) in {1: 2}")
	for _, expr := range []string{
		"dyn(true) in {true: 1}", "1 in {1: 2}", "1u in {1u: 2}",
		"'a' in dyn({'a': 1})", "b'x' in [b'x']", "[1] in [[1]]",
	} {
		if _, err := Translate(expr, opts); err != nil {
			t.Errorf("Translate(%q): %v", expr, err)
		}
	}
	opts = Options{PathAttrs: PathAttrsForLeanType("Std.HashMap UInt32 String", 0)}
	reject("dyn(b'x') in this")
	reject("dyn(true) in this")
	if _, err := Translate("dyn(1u) in this", opts); err != nil {
		t.Errorf("uint lookup in a protobuf uint32 map: %v", err)
	}
}

func TestDurationBoundsAgainstCEL(t *testing.T) {
	for _, s := range []string{
		"9223372036854775807ns", "9223372036854775807.4ns", "9223372036854775807.99999999999999999ns",
		"-9223372036854775808ns", "-9223372036854775808.99999999999999999ns",
	} {
		value := types.String(s).ConvertToType(types.DurationType)
		got, err := Translate("duration('"+s+"')", Options{})
		if types.IsError(value) {
			if got != nil || err == nil || !strings.Contains(err.Error(), "invalid duration literal") {
				t.Errorf("duration(%q) = %v, %v, cel-go rejected it", s, got, err)
			}
		} else {
			d := value.(types.Duration).Nanoseconds()
			want := "Cel.Duration.mk " + leanIntArg(d/1e9) + " " + leanIntArg(d%1e9)
			if err != nil || got.Lean != want {
				t.Errorf("duration(%q) = %v, %v, want %s", s, got, err, want)
			}
		}
		// dyn bypasses literal folding, so a null test must retain the parser guard.
		expr := "dyn(duration(dyn('" + s + "'))) != null"
		got, err = Translate(expr, Options{})
		if err != nil || got.Lean != `(if h : Cel.durationOk "`+s+`" then True else False)` {
			t.Errorf("%s lost its duration guard: %v, %v", expr, got, err)
		}
	}
}

// Numeric domains (descriptor-supplied) do two things the type-free
// translation cannot: they reject literals that Lean would silently wrap into
// the field's fixed-width type, and they lift 32-bit proto integers to the
// width CEL actually computes at, making the overflow guards CEL-exact.
func TestNumericDomainWidening(t *testing.T) {
	tests := []struct {
		name  string
		attrs map[string]PathAttr
		cel   string
		want  string
	}{
		// int32 arithmetic is CEL-exact after widening: the guard is the
		// 64-bit condition CEL itself applies, not the conservative 32-bit one.
		{"int32_mul", map[string]PathAttr{"": PathInt32}, `this * 100 <= 1000000`,
			`(if h : Cel.mulOk x.toInt64 100 then x.toInt64 * 100 ≤ 1000000 else False)`},
		// ... which also admits intermediates outside the 32-bit range, exactly
		// as CEL does.
		{"int32_wide_intermediate", map[string]PathAttr{"": PathInt32}, `this + 3000000000 > 0`,
			`(if h : Cel.addOk x.toInt64 3000000000 then x.toInt64 + 3000000000 > 0 else False)`},
		{"int32_div", map[string]PathAttr{"": PathInt32}, `this / 2 == 1`,
			`(if h : Cel.divOk x.toInt64 2 then x.toInt64 / 2 = 1 else False)`},
		{"int32_neg", map[string]PathAttr{"": PathInt32}, `-this < 0`,
			`(if h : Cel.negOk x.toInt64 then -x.toInt64 < 0 else False)`},
		{"neg_guarded", map[string]PathAttr{"": PathInt64}, `-this < 0`,
			`(if h : Cel.negOk x then -x < 0 else False)`},
		{"ternary_general", map[string]PathAttr{"a": PathInt64, "b": PathInt64, "c": PathInt64},
			`this.a > 0 ? this.b : this.c`, `if x.a > 0 then x.b else x.c`},
		{"ip_version_field", map[string]PathAttr{"version": PathInt32}, `this.addr.isIp(this.version)`,
			`x.addr.isIp x.version.toInt`},
		{"ip_version_guard", map[string]PathAttr{"version": PathInt32}, `this.addr.isIp(this.version + 2)`,
			`(if h : Cel.addOk x.version.toInt64 2 then x.addr.isIp (x.version.toInt64 + 2).toInt else False)`},
		{"signed_sub_zero", nil, `1 - 2 == 0`, `(1 : Int64) - (2 : Int64) = 0`},
		{"signed_sub_negative", nil, `1 - 2 == -1`, `(1 : Int64) - (2 : Int64) = -1`},
		{"negated_sub", nil, `-(1 - 2) == 1`, `-((1 : Int64) - (2 : Int64)) = 1`},
		{"double_negated_sub", nil, `-(-(1 - 2)) == -1`, `-(-((1 : Int64) - (2 : Int64))) = -1`},
		{"uint_div", nil, `1u / 2u == 0u`, `(if h : Cel.divOk (1 : UInt64) (2 : UInt64) then (1 : UInt64) / (2 : UInt64) = 0 else False)`},
		{"signed_mod", nil, `-3 % 2 == -1`, `(if h : Cel.modOk (-3 : Int64) (2 : Int64) then (-3 : Int64) % (2 : Int64) = -1 else False)`},
		{"signed_list", nil, `[1].exists(n, n - 2 == -1)`,
			`let elements := #[(1 : Int64)]; ∃ n ∈ elements, (if h : Cel.subOk n 2 then n - 2 = -1 else False)`},
		{"signed_concat", nil, `([1] + [2]).exists(n, n - 2 == -1)`,
			`let elements := #[(1 : Int64)] + #[(2 : Int64)]; ∃ n ∈ elements, (if h : Cel.subOk n 2 then n - 2 = -1 else False)`},
		{"signed_mapped_literal", nil, `[1].map(v, 1).exists(n, n - 2 == -1)`,
			`let elements := #[(1 : Int64)].map (fun v => (1 : Int64)); ∃ n ∈ elements, (if h : Cel.subOk n 2 then n - 2 = -1 else False)`},
		{"signed_list_index", nil, `[1][0] - 2 == -1`,
			`(if h : (#[(1 : Int64)][(0 : Int64)]?).isSome then if h_1 : Cel.subOk ((#[(1 : Int64)][(0 : Int64)]?).get h) 2 then (#[(1 : Int64)][(0 : Int64)]?).get h - 2 = -1 else False else False)`},
		{"conditional_int32", map[string]PathAttr{"": PathInt32}, `(true ? 3000000000 : this) == 3000000000`,
			`(if True then (3000000000 : Int64) else x.toInt64) = 3000000000`},
		{"conditional_uint32", map[string]PathAttr{"": PathUInt32}, `(false ? this : 4294967296u) == 0u`,
			`(if False then x.toUInt64 else (4294967296 : UInt64)) = 0`},
		{"conditional_gains_domain", map[string]PathAttr{"": PathUInt32}, `(true ? 4294967296u : 7u) == this`,
			`(if True then (4294967296 : UInt64) else (7 : UInt64)) = x.toUInt64`},
		{"conditional_float", map[string]PathAttr{"": PathFloat}, `(true ? 1.5 : this) == 1.5`,
			`Cel.floatEq (if True then (Float.ofBits 0x3ff8000000000000) else x.toFloat) (Float.ofBits 0x3ff8000000000000)`},
		{"uint32_sub", map[string]PathAttr{"": PathUInt32}, `this - 1u >= 0u`,
			`(if h : Cel.subOk x.toUInt64 1 then x.toUInt64 - 1 ≥ 0 else False)`},
		{"enum_arith", map[string]PathAttr{"": PathEnumInt}, `this + 1 == 2`,
			`(if h : Cel.addOk x.toInt32.toInt64 1 then x.toInt32.toInt64 + 1 = 2 else False)`},
		// 64-bit fields are already at CEL width: unchanged.
		{"int64_mul", map[string]PathAttr{"": PathInt64}, `this * 100 <= 1000000`,
			`(if h : Cel.mulOk x 100 then x * 100 ≤ 1000000 else False)`},
		// No arithmetic: no widening, so the emitted proposition stays the one
		// a Lean author would write over the field's own type.
		{"int32_plain_compare", map[string]PathAttr{"": PathInt32}, `this > 3`, `x > 3`},
		// `float` fields widen to Float: CEL evaluates every numeric operation
		// on them at double precision, and a double literal generally has no
		// exact Float32 counterpart.
		{"float_widen_arith", map[string]PathAttr{"": PathFloat}, `this * 2.0 < 5.0`,
			`(if h : Cel.mulOk x.toFloat (Float.ofBits 0x4000000000000000) then if h_1 : Cel.floatOrderOk (x.toFloat * (Float.ofBits 0x4000000000000000)) (Float.ofBits 0x4014000000000000) then x.toFloat * (Float.ofBits 0x4000000000000000) < (Float.ofBits 0x4014000000000000) else False else False)`},
		{"float_widen_compare", map[string]PathAttr{"": PathFloat}, `this <= 1.1`,
			`(if h : Cel.floatOrderOk x.toFloat (Float.ofBits 0x3ff199999999999a) then x.toFloat ≤ (Float.ofBits 0x3ff199999999999a) else False)`},
		// The literal is beyond Float32's finite range but an ordinary double:
		// widened, the comparison is exactly CEL's.
		{"float_widen_magnitude", map[string]PathAttr{"": PathFloat}, `this < 1e40`,
			`(if h : Cel.floatOrderOk x.toFloat (Float.ofBits 0x483d6329f1c35ca5) then x.toFloat < (Float.ofBits 0x483d6329f1c35ca5) else False)`},
		// double fields are already at CEL's width.
		{"double_plain", map[string]PathAttr{"": PathDouble}, `this <= 1.1`, `(if h : Cel.floatOrderOk x (Float.ofBits 0x3ff199999999999a) then x ≤ (Float.ofBits 0x3ff199999999999a) else False)`},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := Translate(tt.cel, Options{PathAttrs: tt.attrs})
			if err != nil {
				t.Fatalf("Translate(%q): %v", tt.cel, err)
			}
			if got.Lean != tt.want {
				t.Errorf("Translate(%q)\n  got:  %s\n  want: %s", tt.cel, got.Lean, tt.want)
			}
		})
	}

	// Comparing proto scalars of different widths: CEL compares them
	// directly, so the narrower one is lifted to the wider Lean type.
	fields := map[string]ThisField{
		"small": {Text: "small"}, "big": {Text: "big"}, "n": {Text: "n"},
		"f": {Text: "f"}, "d": {Text: "d"},
	}
	attrs := map[string]PathAttr{
		"small": PathInt32, "big": PathInt64, "n": PathUInt32,
		"f": PathFloat, "d": PathDouble,
	}
	mixed := []struct{ cel, want string }{
		{`this.small < this.big`, `small.toInt64 < big`},
		{`this.big == this.small`, `big = small.toInt64`},
		{`this.f < this.d`, `(if h : Cel.floatOrderOk f.toFloat d then f.toFloat < d else False)`},
		{`this.d == this.f`, `Cel.floatEq d f.toFloat`},
		{`this.small + 1 > this.big`,
			`(if h : Cel.addOk small.toInt64 1 then small.toInt64 + 1 > big else False)`},
		{`this.n * 2u > 100u`,
			`(if h : Cel.mulOk n.toUInt64 2 then n.toUInt64 * 2 > 100 else False)`},
	}
	for _, tt := range mixed {
		got, err := Translate(tt.cel, Options{ThisFields: fields, PathAttrs: attrs})
		if err != nil {
			t.Fatalf("Translate(%q): %v", tt.cel, err)
		}
		if got.Lean != tt.want {
			t.Errorf("Translate(%q)\n  got:  %s\n  want: %s", tt.cel, got.Lean, tt.want)
		}
	}
}

// Literals outside the annotated field's domain would elaborate by wrapping
// (Lean has no range check on `(3000000000 : Int32)`), so they are rejected at
// generation time.
func TestNumericDomainRejects(t *testing.T) {
	fields := map[string]ThisField{
		"stock": {Text: "stock"}, "batch": {Text: "batch"}, "items": {Text: "items"},
	}
	tests := []struct {
		name  string
		attrs map[string]PathAttr
		this  map[string]ThisField
		cel   string
		frag  string
	}{
		{"int32_gt", map[string]PathAttr{"": PathInt32}, nil, `this < 3000000000`,
			"literal 3000000000 is outside the domain of the int32 value"},
		{"int32_lt", map[string]PathAttr{"": PathInt32}, nil, `-3000000000 <= this`,
			"literal -3000000000 is outside the domain of the int32 value"},
		{"int32_eq", map[string]PathAttr{"": PathInt32}, nil, `this == 2147483648`,
			"outside the domain of the int32 value"},
		{"uint32_negative", map[string]PathAttr{"": PathUInt32}, nil, `this > -1`,
			"negative literal -1 cannot be represented by the unsigned uint32 field"},
		{"uint32_wide", map[string]PathAttr{"": PathUInt32}, nil, `this != 4294967296u`,
			"outside the domain of the uint32 value"},
		{"int64_uint_max", map[string]PathAttr{"": PathInt64}, nil, `this == 18446744073709551615u`,
			"outside the domain of the int64 value"},
		{"in_list", map[string]PathAttr{"": PathInt32}, nil, `this in [1, 2, 5000000000]`,
			"outside the domain of the int32 value"},
		{"message_rule_leaf", map[string]PathAttr{"stock": PathInt32}, fields,
			`this.stock < 3000000000`, "outside the domain of the int32 value"},
		{"message_rule_uint", map[string]PathAttr{"batch": PathUInt32}, fields,
			`this.batch == -5`, "negative literal -5"},
		// Map-selection leaves are typed too (`m.k` on a map<string, int32>).
		{"map_value_leaf", map[string]PathAttr{"": PathMapSelect, "[]": PathString, "counts": PathInt32}, nil,
			`this.counts > 3000000000`, "outside the domain of the int32 value"},
		// Comprehension binders and indexed elements carry the container's
		// element typing, so their literals are range-checked as well.
		{"binder_elem", map[string]PathAttr{"[]": PathInt32}, nil,
			`this.all(v, v > 3000000000)`, "outside the domain of the int32 value"},
		{"binder_elem_field", map[string]PathAttr{"[].qty": PathInt32}, nil,
			`this.all(o, o.qty > 3000000000)`, "outside the domain of the int32 value"},
		{"nested_binder_elem", map[string]PathAttr{"[].lots[]": PathUInt32}, nil,
			`this.all(o, o.lots.all(n, n == -1))`, "negative literal -1"},
		{"index_elem", map[string]PathAttr{"items[*].qty": PathInt32}, fields,
			`this.items[0].qty < 3000000000`, "outside the domain of the int32 value"},
		{"map_index_value", map[string]PathAttr{"": PathMapSelect, "[*]": PathUInt32}, nil,
			`this['k'] == -1`, "negative literal -1"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			_, err := Translate(tt.cel, Options{ThisFields: tt.this, PathAttrs: tt.attrs})
			if err == nil {
				t.Fatalf("Translate(%q) succeeded, want error containing %q", tt.cel, tt.frag)
			}
			if !strings.Contains(err.Error(), tt.frag) {
				t.Errorf("Translate(%q) error = %v, want substring %q", tt.cel, err, tt.frag)
			}
		})
	}

	// Without descriptor knowledge nothing is rejected (the standalone
	// translator has no field type to check against).
	if _, err := Translate(`this < 3000000000`, Options{}); err != nil {
		t.Errorf("untyped translation should not range-check: %v", err)
	}
	// In-domain literals stay accepted, including at the boundaries.
	for _, ok := range []string{`this >= -2147483648`, `this <= 2147483647`, `this in [0, 1]`} {
		if _, err := Translate(ok, Options{PathAttrs: map[string]PathAttr{"": PathInt32}}); err != nil {
			t.Errorf("Translate(%q): unexpected error %v", ok, err)
		}
	}
}

// Literal regex patterns must be inside the Lean engine's subset and are
// reported for #guard emission.
func TestRegexGate(t *testing.T) {
	got, err := Translate(`this.matches('^a+$') && this.matches('^a+$') || this.matches('b')`, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if want := []string{"^a+$", "b"}; len(got.Regexes) != 2 || got.Regexes[0] != want[0] || got.Regexes[1] != want[1] {
		t.Errorf("Regexes = %v, want %v", got.Regexes, want)
	}
	if _, err := Translate(`this.matches('(?i)abc')`, Options{}); err == nil ||
		!strings.Contains(err.Error(), "outside the supported RE2 subset") {
		t.Errorf("unsupported pattern: err = %v, want subset error", err)
	}
	for _, expr := range []string{
		`this.matches(this)`,
		`matches(this, this)`,
		`!this.matches(this)`,
		`[this].exists(s, s.matches(this))`,
	} {
		if _, err := Translate(expr, Options{}); err == nil ||
			!strings.Contains(err.Error(), "requires a string-literal pattern") {
			t.Errorf("dynamic pattern %q: err = %v, want literal-pattern error", expr, err)
		}
	}
}

func TestMessageNullComparison(t *testing.T) {
	for _, test := range []struct{ expression, want string }{
		{`this.a == null`, `False`},
		{`null != this.a`, `True`},
		{`this.a.b != null`, `True`},
	} {
		result, err := Translate(test.expression, Options{PathAttrs: map[string]PathAttr{
			"a": PathMessage, "a.b": PathMessage,
		}})
		if err != nil {
			t.Fatal(err)
		}
		if result.Lean != test.want {
			t.Errorf("%s: got %s, want %s", test.expression, result.Lean, test.want)
		}
	}
	result, err := Translate(`this[0] != null`, Options{PathAttrs: map[string]PathAttr{
		IndexElem(""): PathMessage,
	}})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(result.Lean, "isSome") || !strings.Contains(result.Lean, "then True else False") {
		t.Errorf("indexed message comparison dropped definedness: %s", result.Lean)
	}
}

func TestConditionalMessageNullComparison(t *testing.T) {
	opts := Options{
		ThisFields: map[string]ThisField{"request": {Text: "request", Has: "true"}},
		PathAttrs:  map[string]PathAttr{"request.user_id": PathUInt64, "request.child": PathMessage},
		PathFields: map[string]ThisField{
			"request.child": {Text: "(request.child.getD default)", Has: "request.child.isSome"},
		},
	}
	for _, tc := range []struct{ expr, want string }{
		{"(this.request.user_id == 0u ? dyn(null) : this.request.child) != null",
			"if request.user_id = 0 then False else True"},
		{"(this.request.user_id == 0u ? dyn(null) : this.request.child) == null",
			"if request.user_id = 0 then True else False"},
		{"null != (this.request.user_id == 0u ? this.request.child : dyn(null))",
			"if request.user_id = 0 then True else False"},
		{"null == (this.request.user_id == 0u ? this.request.child : dyn(null))",
			"if request.user_id = 0 then False else True"},
		{"dyn(true ? dyn(null) : (false ? null : dyn(this.request.child))) != dyn(null)",
			"if True then False else if False then False else True"},
		{"(false ? dyn(null) : duration('1s')) != null", "if False then False else True"},
		{"(true ? [] : dyn(null)) == null", "if True then False else True"},
		{"(true ? dyn(this.request.user_id) : null) == null", "if True then False else True"},
		{"has(this.request.child)", "request.child.isSome"},
	} {
		got, err := Translate(tc.expr, opts)
		if err != nil {
			t.Fatal(err)
		}
		if got.Lean != tc.want {
			t.Errorf("%s: got %s, want %s", tc.expr, got.Lean, tc.want)
		}
	}
	const test = "(this.request.user_id == 0u ? dyn(null) : this.request.child) != null"
	if _, err := Certify(test, opts, CertificateOptions{}); err == nil || !strings.Contains(err.Error(), "nullable conditional") {
		t.Errorf("expected unsupported nullable certificate, got %v", err)
	}
	opts.PathFields["request.child"] = ThisField{Text: "(request.child.getD default)"}
	opts.PathAttrs["request.child"] = PathMessageField
	if got, err := Translate(test, opts); err != nil || got.Lean != "if request.user_id = 0 then False else True" {
		t.Errorf("comparing the protobuf value should not require a presence view: %v, %v", got, err)
	}
}

func TestConditionalOptionNullComparison(t *testing.T) {
	got, err := Translate("(false ? dyn(null) : this) != null", Options{
		PathAttrs: PathAttrsForLeanType("Option Child", 0),
	})
	if err != nil {
		t.Fatal(err)
	}
	if got.Lean != "if False then False else x.isSome" {
		t.Errorf("conditional lost the Option presence check: %s", got.Lean)
	}
}

func TestConditionalRequiresResolvedBranches(t *testing.T) {
	const expr = "'x' + dyn(true ? dyn(this) : 'y') != null"
	for _, typ := range []string{"", "UInt64", "Bool", "Array String", "ByteArray"} {
		if got, err := Translate(expr, Options{PathAttrs: PathAttrsForLeanType(typ, 0)}); err == nil {
			t.Errorf("%s with this=%q translated to %s", expr, typ, got.Lean)
		}
	}
	for _, expr := range []string{
		"true ? dyn(this) : 'y'",
		"false ? 'y' : dyn(this)",
		"true ? [dyn(this)] : ['y']",
		"false ? {'k': 'x'} : {dyn(this): 'y'}",
		"dyn(true ? dyn(this) : 'y') != null",
		"null == dyn(false ? 'x' : dyn(1))",
		"dyn(true ? dyn(null) : (false ? 1 : 'x')) != null",
		"dyn(true ? (true ? null : 1) : 'x') != null",
		"dyn(1 ? 'x' : 'y') != null",
		"[1].all(this, 'x' + dyn(true ? dyn(this) : 'y') != null)",
	} {
		if got, err := Translate(expr, Options{}); err == nil {
			t.Errorf("%s silently translated to %s", expr, got.Lean)
		}
	}
	for _, tc := range []struct{ expr, typ string }{
		{expr, "String"},
		{"['x'].all(this, 'x' + dyn(true ? dyn(this) : 'y') != null)", "UInt64"},
	} {
		if _, err := Translate(tc.expr, Options{PathAttrs: PathAttrsForLeanType(tc.typ, 0)}); err != nil {
			t.Errorf("%s: %v", tc.expr, err)
		}
	}
}

func TestUnaryOperatorTypes(t *testing.T) {
	for _, expr := range []string{
		"dyn(b'x' + (-dyn(b'y'))) != null", "-dyn(b'y')", "-dyn(this)", "-this",
		"-dyn(1u)", "-dyn(null)", "-dyn(duration('1s'))", "-dyn([1])", "-dyn({})",
		"!dyn(this)", "!dyn(1)", "!dyn('x')", "dyn(!dyn(b'x')) != null",
	} {
		if got, err := Translate(expr, Options{}); err == nil {
			t.Errorf("Translate(%q) = %s, expected an operand type error", expr, got.Lean)
		}
	}
	for _, typ := range []string{
		"Int32", "Int64", "Float32", "Float", "UInt32", "UInt64", "ByteArray", "String",
		"Bool", "List Int32", "Array Int32", "Std.HashMap String Bool", "Cel.Duration",
		"Cel.Timestamp", "Sample", "Option Sample",
	} {
		opts := Options{PathAttrs: PathAttrsForLeanType(typ, 0)}
		numeric := typ == "Int32" || typ == "Int64" || typ == "Float32" || typ == "Float"
		for _, tc := range []struct {
			expr string
			ok   bool
		}{
			{"-dyn(this) < 0", numeric},
			{"dyn(-dyn(this)) != null", numeric},
			{"!dyn(this)", typ == "Bool"},
		} {
			got, err := Translate(tc.expr, opts)
			if (err == nil) != tc.ok {
				t.Errorf("%s on %s: got %v, %v, want success=%v", tc.expr, typ, got, err, tc.ok)
			}
		}
	}
}

func TestStrictBooleanComparisons(t *testing.T) {
	const fallible = "(!(1 / 0 == 0))"
	for _, op := range []string{"<", "<=", ">", ">=", "==", "!="} {
		for _, cmp := range []string{fallible + " " + op + " true", "true " + op + " " + fallible} {
			for _, expr := range []string{cmp, "dyn(" + cmp + ") != null", "!(null == dyn(" + cmp + "))"} {
				got, err := Translate(expr, Options{})
				if err != nil {
					t.Errorf("%s: %v", expr, err)
					continue
				}
				// A successful false is a value. An evaluation error satisfies
				// neither the true nor the false branch of the guard.
				guard, _, ok := strings.Cut(got.Lean, "else False)) then ")
				if !ok || !strings.Contains(guard, " ∨ ") || strings.Count(guard, "Cel.divOk") != 2 ||
					(expr == cmp && !strings.Contains(got.Lean, "decide (if")) {
					t.Errorf("%s lost Boolean definedness: %s", expr, got.Lean)
				}
			}
		}
	}
}

func TestNullComparisonDefinedness(t *testing.T) {
	opts := Options{PathAttrs: PathAttrsForLeanType("UInt64", 0)}
	for _, tc := range []struct{ operand, guard string }{
		{"double('bad')", "False"},
		{"1 / 0", "Cel.divOk (1 : Int64) (0 : Int64)"},
		{"int('bad')", `Cel.toIntOk "bad"`},
		{"double(int('bad'))", `Cel.toIntOk "bad"`},
		{"timestamp(dyn('bad'))", `Cel.timestampOk "bad"`},
		{"duration(dyn('bad'))", `Cel.durationOk "bad"`},
		{"[1][2]", "(#[(1 : Int64)][(2 : Int64)]?).isSome"},
	} {
		value := "(this == 0u ? dyn(null) : dyn(" + tc.operand + "))"
		for _, test := range []struct{ expr, want string }{
			{value + " != null", "x = 0 ∧ False ∨ ¬x = 0 ∧ (if h : " + tc.guard + " then True else False)"},
			{value + " == null", "x = 0 ∧ True ∨ ¬x = 0 ∧ (if h : " + tc.guard + " then False else False)"},
			{"!(null == " + value + ")", "x = 0 ∧ ¬True ∨ ¬x = 0 ∧ (if h : " + tc.guard + " then ¬False else False)"},
			{"dyn(" + tc.operand + ") != null", "(if h : " + tc.guard + " then True else False)"},
		} {
			got, err := Translate(test.expr, opts)
			if err != nil {
				t.Fatalf("%s: %v", test.expr, err)
			}
			if got.Lean != test.want {
				t.Errorf("%s: got %s, want %s", test.expr, got.Lean, test.want)
			}
		}
	}
}

func TestNullComparisonChecksEntireOperand(t *testing.T) {
	for _, operand := range []string{
		"dyn(this)", "[dyn(this), 'x']", "{'x': dyn(this)}", "this == 1", "this != null",
		"has(this.missing)", "this.startsWith('x')", "dyn(1).isEmail()", "'x'.dyn()",
		"dyn(1) && true", "1 in dyn(false)", "dyn(false).all(i, true)", "[1].filter(i, dyn(i))",
		"dyn((!(1 / 0 == 0)).contains('x'))", "true ? 1 : dyn(!2)",
	} {
		for _, expr := range []string{"(" + operand + ") != null", "null == dyn(" + operand + ")"} {
			if got, err := Translate(expr, Options{}); err == nil {
				t.Errorf("%s erased an unchecked operand: %s", expr, got.Lean)
			}
		}
	}
	for _, expr := range []string{"dyn(this) != null", "dyn(true ? this : ['x']) != null"} {
		if got, err := Translate(expr, Options{PathAttrs: map[string]PathAttr{"": PathArray}}); err == nil {
			t.Errorf("%s inferred a missing element type: %s", expr, got.Lean)
		}
	}
	for _, expr := range []string{
		"dyn(true ? 1 / 0 : 42) != null", "null == dyn(false ? 42 : 1 / 0)",
		"dyn((!(1 / 0 == 0)) ? 1 : 2) != null",
	} {
		got, err := Translate(expr, Options{})
		if err != nil || !strings.Contains(got.Lean, ".isSome") || !strings.Contains(got.Lean, "Cel.divOk") {
			t.Errorf("%s lost conditional definedness: %v, %v", expr, got, err)
		}
	}
}

func TestNullComparisonConversions(t *testing.T) {
	if got, err := Translate("double(this) > 0.0", Options{}); err != nil || !strings.Contains(got.Lean, "Cel.toDoubleOk") {
		t.Errorf("unresolved double() lost the string conversion guard: %v, %v", got, err)
	}
	opts := Options{PathAttrs: PathAttrsForLeanType("String", 0)}
	for _, expr := range []string{
		"double(dyn(false)) != null", "bytes(dyn(1)) != null",
		"timestamp('bad') != null", "duration('bad') == null",
	} {
		if _, err := Translate(expr, opts); err == nil {
			t.Errorf("expected unsupported or invalid conversion in %s", expr)
		}
	}
	for _, expr := range []string{
		"double(this) != null", "null == dyn(double(this))",
		"(false ? dyn(null) : dyn([double(this)])) != null",
		"(double(this) == 1.0 ? dyn(null) : dyn(this)) != null",
		"double(dyn('1.5')) != null",
	} {
		got, err := Translate(expr, opts)
		if err != nil || !strings.Contains(got.Lean, "Cel.toDoubleOk") {
			t.Errorf("%s lost the string conversion guard: %v, %v", expr, got, err)
		}
	}
	for _, expr := range []string{"double('1.5') != null", "null != double(1u)", "bytes(this) != null"} {
		got, err := Translate(expr, opts)
		if err != nil || got.Lean != "True" {
			t.Errorf("%s: got %v, %v, want True", expr, got, err)
		}
	}
}

func TestRejectInvalidBinaryOverloads(t *testing.T) {
	opts := Options{PathAttrs: PathAttrsForLeanType("UInt64", 0)}
	for _, expr := range []string{
		"(this == 0u ? dyn(null) : dyn(bytes(b'x') + dyn(1))) != null",
		"(this == 0u ? dyn(null) : dyn('x' + dyn(1))) != null",
		"bytes(b'x') + dyn(1)",
		"dyn(1u) + dyn([1])",
		"dyn(b'x') + dyn('x')",
		"null == dyn([1] + dyn(1 + 2))",
		"dyn({}) + dyn({}) != null",
		"dyn(true) + false != null",
		"dyn(timestamp('2020-01-01T00:00:00Z')) + timestamp('2020-01-02T00:00:00Z') != null",
		"dyn('x') - dyn('y') != null",
		"dyn(this) * dyn('x') != null",
		"dyn(b'x') / dyn(1) != null",
		"dyn(1.0) % dyn(2.0) != null",
		"dyn(b'x' < dyn(1)) != null",
		"dyn(1) <= dyn('x')",
		"dyn([1]) > dyn([2])",
		"dyn('x') >= dyn(b'x')",
	} {
		got, err := Translate(expr, opts)
		if got != nil || err == nil || !strings.Contains(err.Error(), "no matching overload") {
			t.Errorf("Translate(%q) = %v, %v, want an overload error", expr, got, err)
		}
	}
	// With no descriptor Lean can usually check the type of this, but
	// folding the comparison would erase the entire operation.
	for _, expr := range []string{"'x' + dyn(this) != null", "null == dyn(this < 1)"} {
		if got, err := Translate(expr, Options{}); err == nil {
			t.Errorf("Translate(%q) = %s, want an error for unresolved operand types", expr, got.Lean)
		}
	}
}

func TestCompatibleBinaryOverloads(t *testing.T) {
	for _, expr := range []string{
		"dyn(bytes(b'x') + dyn(b'y')) != null",
		"dyn('x') + dyn('y') != null",
		"dyn([1]) + dyn([]) != null",
		"dyn(1) + dyn(2) != null",
		"dyn(1u) < dyn(2.0)",
		"dyn(false) <= dyn(true)",
		"dyn(duration('1s')) + duration('1s') > duration('0s')",
	} {
		if _, err := Translate(expr, Options{}); err != nil {
			t.Errorf("Translate(%q): %v", expr, err)
		}
	}
}

func TestDescriptorScalarLeaves(t *testing.T) {
	attrs := PathAttrsForLeanType("Array (Std.HashMap String Int64)", 0)
	nodes := descriptorTypes(attrs, nil, map[string]bool{
		"[*][][]": true, "[*][*][*]": true, "[].key[].field": true,
	})
	m := nodes[""].elem
	for name, leaf := range map[string]*valueType{"key": m.key, "value": m.elem} {
		if leaf.elem != nil || leaf.key != nil {
			t.Errorf("path discovery attached children to scalar map %s: %+v", name, leaf)
		}
	}
}

func TestHeterogeneousConditionalCarriers(t *testing.T) {
	for _, tc := range []struct{ carrier, expression, conflict string }{
		{"Array String", "(false ? dyn(this) : [['x']])[0][0] == 'x'", "String and Array"},
		{"List Int64", "(false ? dyn(this) : [[1]])[0][0] == 1", "Int64 and Array"},
		{"Std.HashMap String String", "(false ? dyn(this) : {'k': ['x']})['k'][0] == 'x'", "String and Array"},
		{"Array String", "(true ? [{'k': 'x'}] : dyn(this))[0]['k'] == 'x'", "Std.HashMap and String"},
		{"Array (Array Bool)", "(true ? dyn(this) : [true])[0][0]", "Array and Bool"},
		{"Array UInt32", "(true ? dyn(this) : [0])[0] == 0u", "UInt64 and Int64"},
		{"Array String", "(true ? dyn(this) : [0])[0] == 'x'", "String and Int64"},
		{"Array (Array UInt32)", "(false ? [[0]] : dyn(this))[0][0] == 0u", "Int64 and UInt64"},
		{"Std.HashMap String UInt32", "(true ? dyn(this) : {'k': 0})['k'] == 0u", "UInt64 and Int64"},
		{"Std.HashMap UInt32 String", "(true ? dyn(this) : {0: 'x'})[0u] == 'x'", "UInt64 and Int64"},
		{"Array UInt32", "(true ? dyn(this) : [duration('1s')]).size() == 1", "UInt64 and Cel.Duration"},
		{"Array UInt32", "(true ? dyn(this) : [timestamp('2020-01-01T00:00:00Z')]).size() == 1", "UInt64 and Cel.Timestamp"},
		{"Array UInt32", "(true ? dyn(this) : [b'x']).size() == 1", "UInt64 and ByteArray"},
		{"Array UInt32", "(true ? dyn(this) : ['x']).size() == 1", "UInt64 and String"},
		{"Array UInt32", "(true ? dyn(this) : [true]).size() == 1", "UInt64 and Bool"},
		{"Array Sample", "(true ? dyn(this) : [duration('1s')]).size() == 1", "message and Cel.Duration"},
		{"List Cel.Timestamp", "(false ? [duration('1s')] : dyn(this)).size() == 1", "Cel.Duration and Cel.Timestamp"},
		{"List (Array Cel.Duration)", "(true ? dyn(this) : [[false]]).size() == 1", "Cel.Duration and Bool"},
		{"Array (Std.HashMap String Bool)", "(true ? dyn(this) : [{}, {'x': b'x'}]).size() == 1", "Bool and ByteArray"},
		{"Std.HashMap String (List UInt32)", "(true ? dyn(this) : {'x': [duration('1s')]}).size() == 1", "UInt64 and Cel.Duration"},
		{"Std.HashMap String UInt32", "(true ? dyn(this) : {true: 0u}).size() == 1", "String and Bool"},
		{"Array UInt32", "(true ? dyn(this) : {}).size() == 1", "Array and Std.HashMap"},
		{"String", "(true ? dyn(this) : duration(this)) == 'x'", "String and Cel.Duration"},
		{"String", "(true ? timestamp(this) : dyn(duration(this))) == this", "Cel.Timestamp and Cel.Duration"},
		{"Cel.Timestamp", "(false ? dyn(this) : this - this) <= this", "Cel.Timestamp and Cel.Duration"},
		{"Array UInt32", "(false ? dyn(this) : (true ? [] : [duration('1s')])).size() == 1", "UInt64 and Cel.Duration"},
	} {
		_, err := Translate(tc.expression, Options{PathAttrs: PathAttrsForLeanType(tc.carrier, 0)})
		if err == nil || !strings.Contains(err.Error(), "unsupported: CEL conditional") || !strings.Contains(err.Error(), tc.conflict) {
			t.Errorf("%s: got %v, want unsupported conditional with %s", tc.expression, err, tc.conflict)
		}
	}
}

func TestCompatibleConditionalCarriers(t *testing.T) {
	for _, tc := range []struct{ carrier, expression string }{
		{"Array (List UInt32)", "(true ? dyn(this) : [[]]).size() == 0"},
		{"Std.HashMap String (Array Bool)", "(true ? {} : dyn(this)).size() == 0"},
		{"Array (Std.HashMap String Bool)", "(true ? [{}] : dyn(this)).size() == 0"},
		{"Array Sample", "(true ? dyn(this) : []).size() == 0"},
		{"List Cel.Duration", "(true ? dyn(this) : [duration('1s')]).size() == 0"},
		{"Cel.Timestamp", "(true ? dyn(this) : duration('1s') + this) <= this"},
	} {
		if _, err := Translate(tc.expression, Options{PathAttrs: PathAttrsForLeanType(tc.carrier, 0)}); err != nil {
			t.Errorf("%s on %s: %v", tc.expression, tc.carrier, err)
		}
	}
}

func TestTranslateErrors(t *testing.T) {
	tests := []struct {
		name string
		cel  string
		frag string // expected substring of the error
	}{
		{"unknown_function", `this.fooBar(1)`, `unsupported CEL function "fooBar"`},
		{"free_now", `now < timestamp("2000-01-01T00:00:00Z")`, "explicit evaluation timestamp"},
		{"absolute_now", `this.all(now, .now < timestamp("2000-01-01T00:00:00Z"))`, "explicit evaluation timestamp"},
		{"now_arithmetic", `now - this <= duration('24h')`, "explicit evaluation timestamp"},
		{"mixed_conditional", `(true ? -1 : 18446744073709551615u) == -1`, "conditional requires matching numeric types"},
		{"mixed_arithmetic", `1 - 2u == 0`, "requires matching numeric types"},
		{"struct_literal", `Msg{a: 1} == this`, "message literal"},
		{"timestamp_accessor", `this.getSeconds() > 0`, "getSeconds"},
		{"parse_error", `this ==`, "Syntax error"},
		{"has_non_select", `has(this)`, "field selection"},
		{"macro_var", `this.all(a + 1, true)`, "iteration variable"},
		{"bad_regex", `this.matches('\\bword')`, "outside the supported RE2 subset"},
		{"const_overflow", `this == 9223372036854775807 + 1`, "overflows int64"},
		{"const_underflow", `this == 1u - 2u`, "overflows uint64"},
		{"index_in_filter_body", `this.filter(v, this[v] > 0).size() == 0`, "inside a filter() body"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			_, err := Translate(tt.cel, Options{})
			if err == nil {
				t.Fatalf("Translate(%q) succeeded, want error containing %q", tt.cel, tt.frag)
			}
			if !strings.Contains(err.Error(), tt.frag) {
				t.Errorf("Translate(%q) error = %v, want substring %q", tt.cel, err, tt.frag)
			}
		})
	}
}

func TestBooleanCollectionFormatOverload(t *testing.T) {
	got, err := Translate("this.isIpPrefix([1 == 1][0])", Options{})
	if err != nil || !strings.Contains(got.Lean, ".isIpPrefix (strict := ") {
		t.Fatalf("missing strict Boolean argument: %+v, %v", got, err)
	}
}

func TestFormatArgumentDefinedness(t *testing.T) {
	for _, test := range []struct{ expression, call string }{
		{`this.isIpPrefix(2+2, !(1/0 == 0))`, `x.isIpPrefix ((2 : Int64) + (2 : Int64)).toInt (decide`},
		{`this.isIpPrefix(!(1/0 == 0))`, `x.isIpPrefix (strict := decide`},
		{`this.isHostAndPort(!(1/0 == 0))`, `x.isHostAndPort (decide`},
	} {
		got, err := Translate(test.expression, Options{})
		if err != nil {
			t.Fatal(err)
		}
		// Negation distinguishes an error from successfully returning false.
		// Require either successful outcome before calling the helper.
		guard, _, found := strings.Cut(got.Lean, "then "+test.call)
		if !found || !strings.Contains(guard, " ∨ ") || strings.Count(guard, "Cel.divOk") != 2 {
			t.Errorf("%s lost Boolean definedness: %s", test.expression, got.Lean)
		}
	}
}

func TestConversionLiteralDomains(t *testing.T) {
	for _, test := range []struct{ expression, want string }{
		{`this.isIp(int(4u))`, `(if h : Cel.toIntOk (4 : UInt64) then x.isIp (Cel.toInt (4 : UInt64)).toInt else False)`},
		{`uint(4) == 4u`, `(if h : Cel.toUIntOk (4 : Int64) then Cel.toUInt (4 : Int64) = 4 else False)`},
		{`double(4u)`, `Cel.toDouble (4 : UInt64)`},
		{`string(-4) == '-4'`, `(if h : Cel.toStringOk (-4 : Int64) then Cel.toString (-4 : Int64) = "-4" else False)`},
	} {
		got, err := Translate(test.expression, Options{})
		if err != nil {
			t.Fatal(err)
		}
		if got.Lean != test.want {
			t.Errorf("%s: got %s, want %s", test.expression, got.Lean, test.want)
		}
	}
}

func TestRecursiveCollectionDomains(t *testing.T) {
	for _, test := range []struct{ carrier, expression, want string }{
		{"Array UInt32", "[this][0][0] == 4294967296u", ".toUInt64"},
		{"Array Int32", "[this][0][0] == 2147483648", ".toInt64"},
		{"Array Int32", "[this][0][0] == -2147483649", ".toInt64"},
		{"Array UInt32", "[this].exists(row, row.exists(n, n == 4294967296u))", ".toUInt64"},
		{"Array Int32", "[this].map(row, row).filter(row, true)[0][0] == -2147483649", ".toInt64"},
		{"Array UInt32", "[this, [4294967296u]][0][0] == 4294967296u", ".toUInt64"},
		{"Array UInt32", "[this] == [[1]]", "Cel.Numeric.equal"},
		{"Array UInt32", "[[this]] != [[[-1]]]", "Cel.Numeric.equal"},
		{"Array Int32", "this in [this]", "a.map (fun v => v.toInt64)"},
		{"Array Int32", "[[1u]] in [[this]]", "Cel.Numeric.equal"},
		{"Array UInt32", "{'xs': this}.xs[0] == 4294967296u", ".toUInt64"},
		{"Array UInt32", "(true ? this : [4294967296u])[0] == 0u", ".toUInt64"},
		{"Array UInt32", "(true ? dyn(this) : [0u])[0] == 0u", ".toUInt64"},
		{"List UInt32", "(true ? this : [4294967296u])[0] == 0u", ".toArray"},
		{"List (Array Int32)", "this == [[1u]]", "Cel.Numeric.equal"},
		{"Std.HashMap String UInt32", "(true ? this : {'k': 0u})['k'] == 0u", "x.map (fun _ v => v.toUInt64)"},
		{"Std.HashMap UInt32 String", "(true ? this : {0u: 'x'})[0u] == 'foo'", ".toUInt64"},
		{"Std.HashMap String (Array UInt32)", "this in [{'k': [1]}]", "Cel.Numeric.equal"},
		{"Std.HashMap UInt32 String", "this == {0: 'foo'}", "Int.ofNat p.1.toUInt64.toNat"},
		{"Array Int32", "{'a': {'b': this}}['a']['b'][0] == 2147483648", ".toInt64"},
		{"Std.HashMap String UInt32", "{'a': this}['a']['b'] == 4294967296u", ".toUInt64"},
		{"Std.HashMap String UInt32", "[this][0].key == 4294967296u", ".toUInt64"},
		{"Array (Std.HashMap UInt32 (Array Int32))", "this[0][0u][0] + 1 == 2147483648", ".toInt64"},
		{"Array Int32", "this.filter(x, x > 0).exists(y, y + 1 > 0)", "Cel.addOk y.toInt64 1"},
		{"Array Int32", "this == [1u]", "Cel.Numeric.equal"},
		{"Array UInt32", "[-1] != this", "Cel.Numeric.equal"},
		{"Std.HashMap UInt32 String", "this[0u] == 'foo'", "Cel.lookupUInt32? x (0 : UInt64)"},
		{"Std.HashMap UInt32 String", "this[4294967296u] == 'foo'", "Cel.lookupUInt32? x (4294967296 : UInt64)"},
		{"Std.HashMap Int32 String", "this[-2147483649] == 'foo'", "Cel.lookupInt32? x (-2147483649 : Int64)"},
		{"Std.HashMap UInt32 String", "this[dyn(0)] == 'foo'", "Cel.toUIntOk (0 : Int64)"},
		{"Std.HashMap UInt32 String", "this[dyn(-1)] == 'foo'", "Cel.toUIntOk (-1 : Int64)"},
		{"Std.HashMap UInt32 String", "this[dyn(4294967296)] == 'foo'", "Cel.toUIntOk (4294967296 : Int64)"},
		{"Std.HashMap Int32 String", "this[dyn(0u)] == 'foo'", "Cel.toIntOk (0 : UInt64)"},
		{"Std.HashMap Int32 String", "this[dyn(2147483648u)] == 'foo'", "Cel.toIntOk (2147483648 : UInt64)"},
		{"Std.HashMap UInt64 String", "this[dyn(-1)] == 'foo'", "Cel.toUIntOk (-1 : Int64)"},
		{"Std.HashMap Int64 String", "this[dyn(0.0)] == 'foo'", "Cel.lookupDoubleInt64? x (Float.ofBits 0x0000000000000000)"},
		{"Std.HashMap UInt64 String", "this[dyn(-1.0)] == 'foo'", "Cel.lookupDoubleUInt64? x"},
		{"Std.HashMap Int32 String", "this[dyn(0.5)] == 'foo'", "Cel.lookupDoubleInt32? x"},
		{"Std.HashMap UInt32 String", "this[dyn(4294967296.0)] == 'foo'", "Cel.lookupDoubleUInt32? x"},
		{"Std.HashMap Int64 String", "this[dyn(9223372036854775808u)] == 'foo'", "Cel.toIntOk (9223372036854775808 : UInt64)"},
		{"Int32", "['foo'][this] == 'foo'", `#["foo"][x.toInt64]?`},
		{"Int64", "['foo'][this] == 'foo'", `#["foo"][x]?`},
		{"Array String", "this[dyn(1u)] == 'ok'", "Cel.Numeric.lookup? x (Cel.Numeric.ofUInt64 (1 : UInt64))"},
		{"List String", "this[dyn(1.0)] == 'ok'", "Cel.Numeric.lookup? x (Cel.Numeric.ofFloat (Float.ofBits 0x3ff0000000000000))"},
	} {
		t.Run(test.expression, func(t *testing.T) {
			opts := Options{PathAttrs: PathAttrsForLeanType(test.carrier, 0)}
			got, err := Translate(test.expression, opts)
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(got.Lean, test.want) {
				t.Errorf("missing %q in %s", test.want, got.Lean)
			}
		})
	}
}

func TestSparseIndexReceiver(t *testing.T) {
	// A selected path, even with a known value type, can be a map.
	for _, attrs := range []map[string]PathAttr{
		{"": PathMessage},
		{"": PathMessage, "labels[*]": PathString},
	} {
		for expr, lookup := range map[string]string{
			"this.labels[1u] == 'ok'":  "x.labels[(1 : UInt64)]?",
			"this.labels['a'] == 'ok'": `x.labels["a"]?`,
		} {
			got, err := Translate(expr, Options{PathAttrs: attrs})
			if err != nil || !strings.Contains(got.Lean, lookup) {
				t.Errorf("%s with %v: got %v, %v, want %s", expr, attrs, got, err, lookup)
			}
		}
	}
	opts := Options{PathAttrs: map[string]PathAttr{"": PathMessage, "labels": PathArray}}
	if _, err := Translate("this.labels['a'] == 'ok'", opts); err == nil || !strings.Contains(err.Error(), "list index must be numeric") {
		t.Errorf("expected a numeric index check for a known array, got %v", err)
	}
}

func TestMergedMessageOrigins(t *testing.T) {
	for _, tc := range []struct {
		expression string
		domain     PathAttr
		want       string
	}{
		{"(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == 4294967296u", PathUInt32, ".count.toUInt64"},
		{"(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == 2147483648", PathInt32, ".count.toInt64"},
	} {
		paths, err := SelectPaths(tc.expression)
		if err != nil || !paths["rows[*].count"] {
			t.Fatalf("%s lost field path: %v, %v", tc.expression, paths, err)
		}
		got, err := Translate(tc.expression, Options{PathAttrs: map[string]PathAttr{
			"": PathMessage, "tag": PathString, "rows[]": PathMessage, "rows[*]": PathMessage, "rows[*].count": tc.domain,
		}})
		if err != nil || !strings.Contains(got.Lean, tc.want) {
			t.Errorf("%s lost field width: %+v, %v", tc.expression, got, err)
		}
	}

	// Each possible source of a computed member needs its descriptor and
	// terminal use recorded, including the alternatives after the first.
	for _, expression := range []string{
		"(false ? {'a': this.rows} : {'b': this.more})['b'][0].count",
		"{'a': this.rows, 'b': this.more}['b'][0].count",
		"[this.rows, this.more][1][0].count",
		"(this.rows + this.more)[0].count",
	} {
		uses, err := SelectUses(expression)
		if err != nil || !uses["rows[*].count"].Value || !uses["more[*].count"].Value {
			t.Errorf("%s lost an alternative: %v, %v", expression, uses, err)
		}
	}
}

func TestComputedMessagePaths(t *testing.T) {
	for _, expression := range []string{
		"this.filter(m, true).exists(y, y.count == 2147483648)",
		"this.map(m, [m]).all(row, row[0].count == -2147483649)",
		"{'rows': this}['rows'].exists(y, y.count + 1 > 0)",
	} {
		paths, err := SelectPaths(expression)
		if err != nil || !paths["[].count"] {
			t.Fatalf("%s lost descriptor path: %v, %v", expression, paths, err)
		}
		got, err := Translate(expression, Options{PathAttrs: map[string]PathAttr{"[].count": PathInt32}})
		if err != nil || !strings.Contains(got.Lean, ".count.toInt64") {
			t.Fatalf("%s lost the numeric domain: %+v, %v", expression, got, err)
		}
	}
}

func TestArrayMapAliases(t *testing.T) {
	attrs := map[string]PathAttr{
		"[]":    PathMapSelect,
		"[*][]": PathUInt32, "[][*]": PathInt32,
	}
	got, err := Translate("this[0][1u] + 1 == 2147483648", Options{PathAttrs: attrs})
	if err != nil || !strings.Contains(got.Lean, "Cel.lookupUInt32?") || !strings.Contains(got.Lean, ".toInt64") {
		t.Fatalf("array iteration and indexing must share the entire map type: %+v, %v", got, err)
	}
}

func TestSparseDescriptorAliases(t *testing.T) {
	// The origin uses [*], but the descriptor was supplied via iteration.
	expr := "(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == 4294967296u"
	got, err := Translate(expr, Options{PathAttrs: map[string]PathAttr{
		"tag": PathString, "rows[]": PathMessage, "rows[].count": PathUInt32,
	}})
	if err != nil || !strings.Contains(got.Lean, ".count.toUInt64") {
		t.Fatalf("lost field type after indexing: %+v, %v", got, err)
	}
	// The map key path is shorter in bytes than its parent map's alias.
	got, err = Translate("this[0][0][0][dyn(0)] == 'foo'", Options{PathAttrs: map[string]PathAttr{
		"[*][*][*]": PathMapSelect, "[][][][]": PathUInt32,
	}})
	if err != nil || !strings.Contains(got.Lean, "Cel.lookupUInt32?") || !strings.Contains(got.Lean, "Cel.toUIntOk") {
		t.Fatalf("lost key type after indexing: %+v, %v", got, err)
	}
}

func TestProtoEnumIdent(t *testing.T) {
	for name, want := range map[string]string{
		"toInt32": "toInt32_", "fromInt32": "fromInt32_", "builder": "builder_",
		"decoder?": "«decoder?_»", "decoder_rep": "decoder_rep_", "decoder_rep_packed": "decoder_rep_packed_",
		"Default.Value": "«Default.Value_»", "Unknown.Value": "«Unknown.Value_»",
		"builder_": "builder_", "encode": "encode", "merge": "merge", "forall": "«forall»", "__": "«__»",
	} {
		if got := ProtoEnumIdent(name); got != want {
			t.Errorf("enum constructor %q rendered as %q, want %q", name, got, want)
		}
	}
}

func TestLeanReservedIdentifiers(t *testing.T) {
	for _, word := range strings.Fields(`
		forall exists fun match with where let have show from by do if then else in for return mut
		macro syntax theorem def structure class instance namespace end open import section variable
		universe axiom opaque abbrev partial unsafe noncomputable private protected scoped local
		attribute deriving extends renaming hiding export set_option rec nomatch nofun calc try catch
		finally unless while repeat break continue Type Sort Prop _ decreasing_by termination_by`) {
		if got := LeanIdent(word); got != "«"+word+"»" {
			t.Errorf("reserved identifier %q rendered as %q", word, got)
		}
	}
}
