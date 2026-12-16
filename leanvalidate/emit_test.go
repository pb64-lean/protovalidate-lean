package leanvalidate

import (
	"strings"
	"testing"
)

func TestProtoModule(t *testing.T) {
	for path, want := range map[string]string{
		"schema/principal.proto":          "Base.principal",
		"schema/filename-with-dash.proto": "Base.«filename-with-dash»",
		"schema/if.proto":                 "Base.«if»",
		"schema/7field.proto":             "Base.«7field»",
		"schema/nested.name.proto":        "Base.«nested.name»",
	} {
		if got := protoModule("Base", path); got != want {
			t.Errorf("protoModule(%q) = %q, want %q", path, got, want)
		}
	}
}

// A field's rules are decided as one dependent-`if` chain whose hypotheses are
// drawn from the fixed h0…h63 pool that every other generated binder is chosen
// to dodge. A longer chain would start shadowing outer binders, so the
// generator must refuse rather than emit subtly wrong Lean.
func TestRuleChainCap(t *testing.T) {
	fg := &fileGen{notes: map[string]bool{}, regexes: map[string]bool{}}
	id := func(s string) string { return s }

	run := func(n int) error {
		rules := make([]loweredRule, n)
		for i := range rules {
			rules[i] = loweredRule{
				id:     "r",
				direct: func(*fileGen, string) (string, int, error) { return "True", precAndOperand, nil },
			}
		}
		var w strings.Builder
		return fg.decisionChain(&w, "  ", &fieldPlan{protoName: "many", rules: rules},
			"x", "many", id, id, "hc")
	}

	if err := run(maxChainRules); err != nil {
		t.Fatalf("a chain of exactly %d rules must still generate: %v", maxChainRules, err)
	}
	err := run(maxChainRules + 1)
	if err == nil {
		t.Fatalf("a chain of %d rules must be refused", maxChainRules+1)
	}
	for _, want := range []string{"field many", "65 rules", "h0…h63"} {
		if !strings.Contains(err.Error(), want) {
			t.Errorf("error %q does not mention %q", err, want)
		}
	}
}

func TestLeanSyntax(t *testing.T) {
	taken := map[string]bool{"validate_1": true}
	for id, want := range map[string]string{"if": "«if»", "validate": "«validate_2»", "mk": "«mk_1»", "schemaValue": "«rule_schemaValue»"} {
		if got := messageRuleName(id, 0, taken); got != want {
			t.Errorf("messageRuleName(%q) = %q, want %q", id, got, want)
		}
	}
	for _, input := range []string{"/-", "-/", "/-/", "-/-", "a\n/-\rb-/"} {
		got := docText(input)
		if strings.Contains(got, "/-") || strings.Contains(got, "-/") || strings.ContainsAny(got, "\r\n") {
			t.Errorf("unsafe comment text %q", got)
		}
	}
	if got := schemaString("\b\f\x1f\x7f\nλ\"\\"); got != `"\u0008\u000c\u001f\u007f\nλ\"\\"` {
		t.Errorf("invalid Lean literal: %s", got)
	}
}

func TestValidatedNames(t *testing.T) {
	taken := map[string]bool{"validate": true, "field_validate": true}
	for name, want := range map[string]string{
		"validate": "field_validate_1", "field_validate": "field_validate",
		"toBase": "field_toBase", "schemaValue": "field_schemaValue",
		"checkPred": "field_checkPred", "forall": "«forall»",
	} {
		if got := validatedMember(name, taken); got != want {
			t.Errorf("validatedMember(%q) = %q, want %q", name, got, want)
		}
	}
}

func TestBaseFieldNames(t *testing.T) {
	for name, want := range map[string]string{
		"toMessage": "toMessage_", "fromMessage": "fromMessage_", "fromMessage?": "«fromMessage?_»",
		"builder": "builder_", "merge": "merge_", "decoder?": "«decoder?_»",
		"decoder_rep": "decoder_rep_", "decoder_rep_packed": "decoder_rep_packed_",
		"Default.Value": "«Default.Value_»", "Unknown.Fields": "«Unknown.Fields_»",
		"encode": "encode_", "decode": "decode_",
		"Encode": "Encode", "encode_": "encode_", "decoder": "decoder",
		"validate": "validate", "forall": "«forall»",
	} {
		field := fieldPlan{protoName: name}
		if got := field.baseName(); got != want {
			t.Errorf("base field %q rendered as %q, want %q", name, got, want)
		}
	}
}
