package leanvalidate

import (
	"flag"
	"math"
	"strings"
	"testing"

	validatepb "buf.build/gen/go/bufbuild/protovalidate/protocolbuffers/go/buf/validate"
	"github.com/google/cel-go/cel"
	"github.com/google/cel-go/common/types"
	"google.golang.org/protobuf/compiler/protogen"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"
	"google.golang.org/protobuf/types/dynamicpb"
)

func TestSignedRangeOrientationUsesExactBounds(t *testing.T) {
	for _, tc := range []struct {
		name         string
		lower, upper int64
		connective   string
	}{
		{"adjacent_above_float_precision", 9007199254740992, 9007199254740993, " && "},
		{"adjacent_below_float_precision", -9007199254740993, -9007199254740992, " && "},
		{"signed_maximum", math.MaxInt64 - 1, math.MaxInt64, " && "},
		{"signed_minimum", math.MinInt64, math.MinInt64 + 1, " && "},
		{"inverted", 9007199254740993, 9007199254740992, " || "},
		{"equal", math.MaxInt64, math.MaxInt64, " || "},
	} {
		t.Run(tc.name, func(t *testing.T) {
			rules, err := lowerIntRules("int64", 0, false, 2, tc.upper, 2, tc.lower, nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			if len(rules) != 1 || !strings.Contains(rules[0].cel, tc.connective) {
				t.Fatalf("bounds [%d,%d] lowered to %#v; expected %q", tc.lower, tc.upper, rules, tc.connective)
			}
		})
	}
}

func schemaIgnoreRequest(t *testing.T, ignore validatepb.Ignore) *protogen.Plugin {
	t.Helper()
	request := authzTestRequest(t, nil, false, false).Request
	file := request.ProtoFile[1]
	parent := file.MessageType[0]
	child := file.MessageType[1]
	parent.Field[0].Options = &descriptorpb.FieldOptions{}
	proto.SetExtension(parent.Field[0].Options, validatepb.E_Field, validatepb.FieldRules_builder{
		Uint64: validatepb.UInt64Rules_builder{Gt: proto.Uint64(0)}.Build(),
		Ignore: &ignore,
	}.Build())
	parent.Field[1].Options = &descriptorpb.FieldOptions{}
	proto.SetExtension(parent.Field[1].Options, validatepb.E_Field, validatepb.FieldRules_builder{Ignore: &ignore}.Build())
	child.Field[0].Options = &descriptorpb.FieldOptions{}
	proto.SetExtension(child.Field[0].Options, validatepb.E_Field, validatepb.FieldRules_builder{
		Uint64: validatepb.UInt64Rules_builder{Gt: proto.Uint64(0)}.Build(),
		Ignore: &ignore,
	}.Build())
	var flags flag.FlagSet
	gen, err := (protogen.Options{ParamFunc: flags.Set}).New(request)
	if err != nil {
		t.Fatal(err)
	}
	return gen
}

func TestIgnoreZeroPreservesExplicitPresence(t *testing.T) {
	gen := schemaIgnoreRequest(t, validatepb.Ignore_IGNORE_IF_ZERO_VALUE)
	file := gen.Files[1]
	implicit, err := lowerFieldRules(file.Messages[0].Fields[0])
	if err != nil || !implicit.ignoreZero {
		t.Fatalf("implicit scalar must retain zero escape: %#v, %v", implicit, err)
	}
	explicit, err := lowerFieldRules(file.Messages[1].Fields[0])
	if err != nil || explicit.ignoreZero || len(explicit.rules) != 1 {
		t.Fatalf("present optional zero must be validated: %#v, %v", explicit, err)
	}
}

func TestIgnoreAlwaysSuppressesRecursiveValidation(t *testing.T) {
	gen := schemaIgnoreRequest(t, validatepb.Ignore_IGNORE_ALWAYS)
	file := gen.Files[1]
	parent, err := newMsgInfo(file.Messages[0])
	if err != nil {
		t.Fatal(err)
	}
	child, err := newMsgInfo(file.Messages[1])
	if err != nil {
		t.Fatal(err)
	}
	child.needsValid = true
	if edge := validFieldEdge(parent, file.Messages[0].Fields[1],
		map[protoreflect.FullName]*msgInfo{child.msg.Desc.FullName(): child},
		map[string]bool{file.Desc.Path(): true}); edge != nil {
		t.Fatal("IGNORE_ALWAYS retained recursive validation of repeated message elements")
	}
}

func TestUniqueRejectsMessageElements(t *testing.T) {
	gen := schemaIgnoreRequest(t, validatepb.Ignore_IGNORE_UNSPECIFIED)
	field := gen.Files[1].Messages[0].Fields[1]
	_, err := lowerRepeated(field, validatepb.RepeatedRules_builder{Unique: proto.Bool(true)}.Build())
	if err == nil || !strings.Contains(err.Error(), "not messages") {
		t.Fatalf("message uniqueness must be rejected: %v", err)
	}
}

func TestCELAbsentMessageObservation(t *testing.T) {
	request := authzTestRequest(t, nil, false, false).Request
	request.ProtoFile[1].MessageType[0].Field[1].Label = descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum()
	gen, err := (protogen.Options{}).New(request)
	if err != nil {
		t.Fatal(err)
	}
	descriptor := gen.Files[1].Messages[0].Desc
	message := dynamicpb.NewMessage(descriptor)
	environment, err := cel.NewEnv(cel.Types(message), cel.Variable("this", cel.ObjectType(string(descriptor.FullName()))))
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		expression string
		accepted   bool
	}{
		{"this.items == null", false},
		{"this.items != null", true},
		{"has(this.items)", false},
		{"this.items.optional_a == 0u", true},
		{"has(this.items.optional_a)", false},
	} {
		t.Run(test.expression, func(t *testing.T) {
			ast, issues := environment.Compile(test.expression)
			if issues.Err() != nil {
				t.Fatal(issues.Err())
			}
			program, err := environment.Program(ast)
			if err != nil {
				t.Fatal(err)
			}
			result, _, err := program.Eval(map[string]any{"this": message})
			if err != nil || result != types.Bool(test.accepted) {
				t.Fatalf("result %v, error %v; expected %v", result, err, test.accepted)
			}
		})
	}
}
