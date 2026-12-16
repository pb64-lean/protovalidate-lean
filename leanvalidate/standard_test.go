package leanvalidate

import (
	"encoding/json"
	"flag"
	"math"
	"strings"
	"testing"

	validatepb "buf.build/gen/go/bufbuild/protovalidate/protocolbuffers/go/buf/validate"
	"github.com/google/cel-go/cel"
	"github.com/google/cel-go/common/types"
	"google.golang.org/protobuf/compiler/protogen"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protodesc"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/reflect/protoregistry"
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
		{"equal", math.MaxInt64, math.MaxInt64, " && "},
	} {
		t.Run(tc.name, func(t *testing.T) {
			rules, err := lowerIntRules("int64", 0, false, 2, tc.upper, 2, tc.lower, nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			wantID := "int64.gte_lte"
			if tc.lower > tc.upper {
				wantID += "_exclusive"
			}
			if len(rules) != 1 || !strings.Contains(rules[0].cel, tc.connective) || rules[0].id != wantID {
				t.Fatalf("bounds [%d,%d] lowered to %#v; expected %q with %q", tc.lower, tc.upper, rules, wantID, tc.connective)
			}
		})
	}
}

func TestEqualNumericBounds(t *testing.T) {
	env, err := cel.NewEnv(cel.Variable("this", cel.IntType))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		lower, upper int
		id           string
		accept       [3]bool // 6, 7, 8
	}{
		{2, 2, "gte_lte", [3]bool{false, true, false}},
		{2, 1, "gte_lt", [3]bool{}},
		{1, 2, "gt_lte", [3]bool{}},
		{1, 1, "gt_lt", [3]bool{}},
	} {
		t.Run(tc.id, func(t *testing.T) {
			rules, err := lowerIntRules("int64", 0, false, tc.upper, 7, tc.lower, 7, nil, nil)
			if err != nil || len(rules) != 1 || rules[0].id != "int64."+tc.id {
				t.Fatalf("unexpected range rule: %#v, %v", rules, err)
			}
			ast, issues := env.Compile(rules[0].cel)
			if issues.Err() != nil {
				t.Fatal(issues.Err())
			}
			program, err := env.Program(ast)
			if err != nil {
				t.Fatal(err)
			}
			for index, want := range tc.accept {
				value := int64(index + 6)
				got, _, err := program.Eval(map[string]any{"this": value})
				if err != nil || got != types.Bool(want) {
					t.Errorf("%s at %d: got %v, %v, want %v", rules[0].cel, value, got, err, want)
				}
			}
		})
	}
}

func TestTimeRangeOrientation(t *testing.T) {
	for _, prefix := range []string{"timestamp", "duration"} {
		for _, tc := range []struct {
			kind, cmp int
			upper     string
			id, want  string
		}{
			{2, 0, "t", "gte_lte", "value ≥ t ∧ value ≤ t"},
			{1, 0, "t", "gt_lt", "value > t ∧ value < t"},
			{1, -1, "s", "gt_lt_exclusive", "value < s ∨ value > t"},
		} {
			rules := lowerOrdered(prefix, false, timeBound(""), tc.kind, timeBound(tc.upper), tc.kind, timeBound("t"), tc.cmp)
			got, _, err := rules[0].direct(nil, "value")
			if err != nil || got != tc.want || rules[0].id != prefix+"."+tc.id {
				t.Errorf("%s.%s: got %s, %s, %v", prefix, tc.id, rules[0].id, got, err)
			}
		}
	}
}

func TestEqualFloatingBounds(t *testing.T) {
	rules := validatepb.FieldRules_builder{
		Double: validatepb.DoubleRules_builder{Gte: proto.Float64(7), Lte: proto.Float64(7)}.Build(),
	}.Build()
	schema, err := schemaStandard(nil, rules)
	if err != nil || strings.Count(schema, "value := 0x401c000000000000, inclusive := true") != 2 {
		t.Fatalf("raw double bounds: %s, %v", schema, err)
	}
	strict := validatepb.FieldRules_builder{
		Double: validatepb.DoubleRules_builder{Gt: proto.Float64(7), Lt: proto.Float64(7)}.Build(),
	}.Build()
	for _, bounds := range []*validatepb.FieldRules{rules, strict} {
		var proof strings.Builder
		schemaFloatingEvidence(&proof, bounds, "")
		if !strings.Contains(proof.String(), ".doubleOrder.lessEqual 0x401c000000000000 0x401c000000000000 = true") {
			t.Fatalf("incorrect equal bound evidence: %s", proof.String())
		}
	}
}

func TestUnsupportedPredefinedRule(t *testing.T) {
	numeric := validatepb.UInt64Rules_builder{Gt: proto.Uint64(0)}.Build()
	desc := numeric.ProtoReflect().Descriptor()
	file, err := protodesc.NewFile(&descriptorpb.FileDescriptorProto{
		Name:       proto.String("custom.proto"),
		Package:    proto.String("custom"),
		Syntax:     proto.String("proto2"),
		Dependency: []string{desc.ParentFile().Path()},
		Extension: []*descriptorpb.FieldDescriptorProto{{
			Name: proto.String("even"), Number: proto.Int32(1001),
			Extendee: proto.String("." + string(desc.FullName())),
			Label:    descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum(),
			Type:     descriptorpb.FieldDescriptorProto_TYPE_BOOL.Enum(),
		}},
	}, protoregistry.GlobalFiles)
	if err != nil {
		t.Fatal(err)
	}
	proto.SetExtension(numeric, dynamicpb.NewExtensionType(file.Extensions().Get(0)), true)
	rules := validatepb.FieldRules_builder{Uint64: numeric}.Build()
	// An unregistered extension is carried in the unknown fields after decoding.
	wire, err := proto.Marshal(rules)
	if err != nil {
		t.Fatal(err)
	}
	unknown := &validatepb.FieldRules{}
	if err := proto.Unmarshal(wire, unknown); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name  string
		rules *validatepb.FieldRules
		want  string
	}{
		{"resolved", rules, "custom.even"},
		{"unresolved", unknown, "unknown rule fields"},
		{"repeated", validatepb.FieldRules_builder{
			Repeated: validatepb.RepeatedRules_builder{Items: rules}.Build(),
		}.Build(), "repeated.items.uint64.(custom.even)"},
		{"map", validatepb.FieldRules_builder{
			Map: validatepb.MapRules_builder{Values: unknown}.Build(),
		}.Build(), "map.values.uint64"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := lowerStandard(nil, tc.rules); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("standard lowering must reject %s: %v", tc.want, err)
			}
			if _, err := schemaStandard(nil, tc.rules); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("schema must reject %s: %v", tc.want, err)
			}
		})
	}
	request := authzTestRequest(t, nil, false, false).Request
	field := request.ProtoFile[1].MessageType[0].Field[0]
	field.Options = &descriptorpb.FieldOptions{}
	proto.SetExtension(field.Options, validatepb.E_Field, rules)
	gen, err := (protogen.Options{}).New(request)
	if err != nil {
		t.Fatal(err)
	}
	if err := Generate(gen, Config{}); err == nil || !strings.Contains(err.Error(), "user_id") || !strings.Contains(err.Error(), "custom.even") {
		t.Fatalf("expected codegen error identifying field and unsupported extension, got %v", err)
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

func TestRepeatedUInt32EqualityPaths(t *testing.T) {
	// The descriptor for not_in is itself a repeated uint32 field.
	msg := (&validatepb.UInt32Rules{}).ProtoReflect().Descriptor()
	want := scalarAttr[protoreflect.Uint32Kind]
	field, err := pathAttrsForField(msg.Fields().ByName("not_in"), "this == [4294967296u]")
	if err != nil || field.attrs["[]"] != want {
		t.Errorf("expected uint32 at [], got %v, %v", field, err)
	}
	message, err := pathAttrsForMessage(msg, "this.not_in == [4294967296u]")
	if err != nil || message.attrs["not_in[]"] != want {
		t.Errorf("expected uint32 at not_in[], got %v, %v", message, err)
	}
}

func TestConditionalMessageCarriers(t *testing.T) {
	input := authzTestRequest(t, nil, false, false).Request
	msg := input.ProtoFile[1].MessageType[0]
	msg.Field = append(msg.Field, &descriptorpb.FieldDescriptorProto{
		Name: proto.String("responses"), Number: proto.Int32(4),
		Label: descriptorpb.FieldDescriptorProto_LABEL_REPEATED.Enum(),
		Type:  descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(), TypeName: proto.String(".example.v1.Response"),
	})
	gen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	request := gen.Files[1].Messages[0]
	for _, tc := range []struct {
		expression string
		compatible bool
	}{
		{"(true ? dyn(this.items) : [this.by_name['key']]).size() == 0", true},
		{"(true ? dyn(this.items) : this.responses).size() == 0", false},
	} {
		opts, err := schemaMessageOptions(request, tc.expression, "x")
		if err != nil {
			t.Fatal(err)
		}
		_, err = (&fileGen{}).translate(tc.expression, opts)
		if tc.compatible && err != nil || !tc.compatible && (err == nil || !strings.Contains(err.Error(), "example.v1.Item and example.v1.Response")) {
			t.Errorf("%s: compatible=%v, got %v", tc.expression, tc.compatible, err)
		}
	}
}

// Exercise the descriptor walk end to end, including the typed protobuf
// environment used by CEL and the value projection in the schema certificate.
func TestComputedRowFieldWidth(t *testing.T) {
	for _, tc := range []struct {
		kind                descriptorpb.FieldDescriptorProto_Type
		literal, projection string
	}{
		{descriptorpb.FieldDescriptorProto_TYPE_UINT32, "4294967296u", ".count.toUInt64"},
		{descriptorpb.FieldDescriptorProto_TYPE_INT32, "4294967296", ".count.toInt64"},
	} {
		t.Run(tc.kind.String(), func(t *testing.T) {
			expr := "(false ? {this.tag: []} : {'k': this.rows})['k'][0].count == " + tc.literal
			request := authzTestRequest(t, nil, false, false).Request
			table, row := request.ProtoFile[1].MessageType[0], request.ProtoFile[1].MessageType[1]
			table.Field, table.NestedType = table.Field[:2], nil
			table.Field[0].Name, table.Field[0].Type = proto.String("tag"), descriptorpb.FieldDescriptorProto_TYPE_STRING.Enum()
			table.Field[1].Name = proto.String("rows")
			row.Field, row.OneofDecl = []*descriptorpb.FieldDescriptorProto{{
				Name: proto.String("count"), Number: proto.Int32(1), Type: tc.kind.Enum(),
			}}, nil
			table.Options = &descriptorpb.MessageOptions{}
			proto.SetExtension(table.Options, validatepb.E_Message, validatepb.MessageRules_builder{
				CelExpression: []string{expr},
			}.Build())
			gen, err := (protogen.Options{}).New(request)
			if err != nil {
				t.Fatal(err)
			}
			message := gen.Files[1].Messages[0]
			input := dynamicpb.NewMessage(message.Desc)
			input.Mutable(message.Desc.Fields().ByName("rows")).List().AppendMutable()
			env, err := cel.NewEnv(cel.Types(input), cel.Variable("this", cel.ObjectType(string(message.Desc.FullName()))))
			if err != nil {
				t.Fatal(err)
			}
			checked, issues := env.Compile(expr)
			if issues.Err() != nil {
				t.Fatal(issues.Err())
			}
			program, err := env.Program(checked)
			if err != nil {
				t.Fatal(err)
			}
			if value, _, err := program.Eval(map[string]any{"this": input}); err != nil || value != types.False {
				t.Fatalf("zero count compared with %s: %v, %v", tc.literal, value, err)
			}
			fg := &fileGen{covered: map[string]bool{message.Desc.ParentFile().Path(): true}}
			certs, err := fg.schemaMessageCELCertificates(message)
			if err != nil || len(certs) != 1 || !strings.Contains(certs[0].Predicate, tc.projection) || !strings.Contains(certs[0].Proof, tc.projection) {
				t.Fatalf("expected descriptor projection %s in predicate and proof, got %v, %v", tc.projection, certs, err)
			}
		})
	}
}

func TestSchemaCELValueBinder(t *testing.T) {
	request := authzTestRequest(t, nil, false, false).Request
	message := request.ProtoFile[1].MessageType[0]
	field := message.Field[0]
	message.Field, message.NestedType = message.Field[:1], nil
	field.Label = descriptorpb.FieldDescriptorProto_LABEL_REPEATED.Enum()
	field.Options = &descriptorpb.FieldOptions{}
	proto.SetExtension(field.Options, validatepb.E_Field, validatepb.FieldRules_builder{
		CelExpression: []string{"this.all(value, value > 0u)"},
	}.Build())
	gen, err := (protogen.Options{}).New(request)
	if err != nil {
		t.Fatal(err)
	}
	if err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleLean"}); err != nil {
		t.Fatal(err)
	}
	output := gen.Response().File[0].GetContent()
	// Both the per-rule certificate and the field proof bind the array as
	// value. Only the inner comprehension variable may be freshened.
	for _, theorem := range []string{"schemaCel1_0_preserves", "schemaField1_preserves"} {
		want := theorem + " (native : _root_.Cel.Source.Primitives.Native) (value : Array UInt64) :\n    (∀ value_1 ∈ value, value_1 > 0)"
		if !strings.Contains(output, want) {
			t.Errorf("%s: expected a fresh comprehension variable and a fixed array binder", theorem)
		}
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

// Evaluate the two authorization policies in AuthorizedServiceTest.lean
// with a typed protobuf request under the synthetic policy root.
func TestCELConditionalMessageNullComparison(t *testing.T) {
	request := authzTestRequest(t, nil, false, false).Request
	child := request.ProtoFile[1].MessageType[0].Field[1]
	child.Name, child.Label = proto.String("child"), descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum()
	gen, err := (protogen.Options{}).New(request)
	if err != nil {
		t.Fatal(err)
	}
	desc := gen.Files[1].Messages[0].Desc
	env, err := cel.NewEnv(cel.Types(dynamicpb.NewMessage(desc)),
		cel.Variable("this", cel.MapType(cel.StringType, cel.ObjectType(string(desc.FullName())))))
	if err != nil {
		t.Fatal(err)
	}
	const value = "(this.request.user_id == 0u ? dyn(null) : this.request.child)"
	for _, test := range []struct {
		expression string
		want       [2]types.Bool // indexed by user_id
	}{
		{value + " != null", [2]types.Bool{types.False, types.True}},
		{value + " == null", [2]types.Bool{types.True, types.False}},
	} {
		checked, issues := env.Compile(test.expression)
		if issues.Err() != nil {
			t.Fatal(issues.Err())
		}
		program, err := env.Program(checked)
		if err != nil {
			t.Fatal(err)
		}
		for id, want := range test.want {
			for _, present := range []bool{false, true} {
				input := dynamicpb.NewMessage(desc)
				input.Set(desc.Fields().ByName("user_id"), protoreflect.ValueOfUint64(uint64(id)))
				if present {
					input.Mutable(desc.Fields().ByName("child"))
				}
				got, _, err := program.Eval(map[string]any{"this": map[string]any{"request": input}})
				if err != nil || got != want {
					t.Errorf("%s for user %d, child present %t: got %v, %v, want %v", test.expression, id, present, got, err, want)
				}
			}
		}
	}
}

func TestOptionalProjections(t *testing.T) {
	input := authzTestRequest(t, nil, false, false).Request
	parent, child := input.ProtoFile[1].MessageType[0], input.ProtoFile[1].MessageType[1]
	child.OneofDecl = append(child.OneofDecl, &descriptorpb.OneofDescriptorProto{Name: proto.String("_name")})
	child.Field = append(child.Field, &descriptorpb.FieldDescriptorProto{
		Name: proto.String("name"), Number: proto.Int32(3), Type: descriptorpb.FieldDescriptorProto_TYPE_STRING.Enum(),
		Proto3Optional: proto.Bool(true), OneofIndex: proto.Int32(2),
	})
	parent.Field[1].Label = descriptorpb.FieldDescriptorProto_LABEL_OPTIONAL.Enum()
	expr := "this.name.startsWith('a') && this.optional_a == this.optional_b && !has(this.optional_a) && has(this.optional_b)"
	parent.Field[1].Options = &descriptorpb.FieldOptions{}
	proto.SetExtension(parent.Field[1].Options, validatepb.E_Field, validatepb.FieldRules_builder{CelExpression: []string{expr}}.Build())
	gen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	msg := dynamicpb.NewMessage(gen.Files[1].Messages[1].Desc)
	msg.Set(msg.Descriptor().Fields().ByName("name"), protoreflect.ValueOfString("alice"))
	msg.Set(msg.Descriptor().Fields().ByName("optional_b"), protoreflect.ValueOfUint64(0))
	env, err := cel.NewEnv(cel.Types(msg), cel.Variable("this", cel.ObjectType(string(msg.Descriptor().FullName()))))
	if err != nil {
		t.Fatal(err)
	}
	ast, issues := env.Compile(expr)
	if issues.Err() != nil {
		t.Fatal(issues.Err())
	}
	program, err := env.Program(ast)
	if err != nil {
		t.Fatal(err)
	}
	if got, _, err := program.Eval(map[string]any{"this": msg}); err != nil || got != types.True {
		t.Fatalf("CEL-Go: got %v, %v", got, err)
	}
	if err := Generate(gen, Config{Prefix: "Valid", BasePrefix: "Base"}); err != nil {
		t.Fatal(err)
	}
	got := gen.Response().File[0].GetContent()
	for _, want := range []string{`.name.getD "").startsWith "a"`, ".optional_a.getD 0", ".optional_b.getD 0", ".optional_a.isSome", ".optional_b.isSome", "schemaCel2_0_preserves"} {
		if !strings.Contains(got, want) {
			t.Errorf("projection missing %q", want)
		}
	}
}

func TestIndexedOptionalMessagePresence(t *testing.T) {
	const expr = "has(this.profiles[0].home.city)"
	input := authzTestRequest(t, nil, false, false).Request
	messages := input.ProtoFile[1].MessageType
	directory, profile, location := messages[0], messages[1], messages[2]
	directory.Field[1].Name = proto.String("profiles")
	directory.Options = &descriptorpb.MessageOptions{}
	proto.SetExtension(directory.Options, validatepb.E_Message, validatepb.MessageRules_builder{
		CelExpression: []string{expr},
	}.Build())
	profile.OneofDecl = []*descriptorpb.OneofDescriptorProto{{Name: proto.String("_home")}}
	profile.Field = []*descriptorpb.FieldDescriptorProto{{
		Name: proto.String("home"), Number: proto.Int32(1), Type: descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(),
		TypeName: proto.String(".example.v1.Response"), Proto3Optional: proto.Bool(true), OneofIndex: proto.Int32(0),
	}}
	location.OneofDecl = []*descriptorpb.OneofDescriptorProto{{Name: proto.String("_city")}}
	location.Field = []*descriptorpb.FieldDescriptorProto{{
		Name: proto.String("city"), Number: proto.Int32(1), Type: descriptorpb.FieldDescriptorProto_TYPE_STRING.Enum(),
		Proto3Optional: proto.Bool(true), OneofIndex: proto.Int32(0),
	}}
	gen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	message := gen.Files[1].Messages[0]
	fg := &fileGen{covered: map[string]bool{message.Desc.ParentFile().Path(): true}}
	certs, err := fg.schemaMessageCELCertificates(message)
	if err != nil || len(certs) != 1 {
		t.Fatalf("expected an indexed presence certificate, got %d, %v", len(certs), err)
	}
	for _, text := range []string{certs[0].Predicate, certs[0].Proof} {
		if !strings.Contains(text, ".home with | none => false | some parent => parent.city.isSome") ||
			strings.Contains(text, ".home.getD") {
			t.Errorf("indexed presence must test the optional ancestor explicitly: %s", text)
		}
	}
}

func TestIgnoredProofRequirements(t *testing.T) {
	input := authzTestRequest(t, nil, false, false).Request
	parent := input.ProtoFile[1].MessageType[0]
	parent.Field[0].Options = &descriptorpb.FieldOptions{}
	proto.SetExtension(parent.Field[0].Options, validatepb.E_Field, validatepb.FieldRules_builder{
		Uint64: validatepb.UInt64Rules_builder{Gt: proto.Uint64(0)}.Build(),
	}.Build())
	ignore := validatepb.Ignore_IGNORE_ALWAYS
	for i, rules := range []validatepb.FieldRules_builder{
		{String: validatepb.StringRules_builder{Email: proto.Bool(true)}.Build()},
		{String: validatepb.StringRules_builder{Pattern: proto.String("ignored")}.Build()},
		{String: validatepb.StringRules_builder{WellKnownRegex: validatepb.KnownRegex_KNOWN_REGEX_HTTP_HEADER_VALUE.Enum()}.Build()},
		{Float: validatepb.FloatRules_builder{Gt: proto.Float32(0), Lt: proto.Float32(1)}.Build()},
	} {
		rules.Ignore = &ignore
		kind := descriptorpb.FieldDescriptorProto_TYPE_STRING
		if rules.Float != nil {
			kind = descriptorpb.FieldDescriptorProto_TYPE_FLOAT
		}
		options := &descriptorpb.FieldOptions{}
		proto.SetExtension(options, validatepb.E_Field, rules.Build())
		parent.Field = append(parent.Field, &descriptorpb.FieldDescriptorProto{
			Name: proto.String([]string{"mail", "word", "header", "rating"}[i]), Number: proto.Int32(int32(i + 4)), Type: kind.Enum(), Options: options,
		})
	}
	gen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	if err := Generate(gen, Config{Prefix: "Valid", BasePrefix: "Base"}); err != nil {
		t.Fatal(err)
	}
	code := gen.Response().File[0].GetContent()
	if !strings.Contains(code, "Request.schema_preserves") {
		t.Fatal("active uint64 rule lost")
	}
	for _, unwanted := range []string{"recognized", ".Compiler.Floating", "have boundOrder", "have pattern", "#guard Cel.Regex"} {
		if strings.Contains(code, unwanted) {
			t.Errorf("ignored proof leaked %q", unwanted)
		}
	}
}

func TestMissingImportedValidation(t *testing.T) {
	input := localInputWithExternalConstrainedChildRequest(t).Request
	input.ProtoFile[2].Service = nil
	gen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	err = Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleBase"})
	if err == nil || !strings.Contains(err.Error(), "valid_deps") || !strings.Contains(err.Error(), "external/child.proto") {
		t.Fatalf("constrained import requires validation, got %v", err)
	}
}

func TestImportedBaseObservations(t *testing.T) {
	input := localInputWithExternalConstrainedChildRequest(t).Request
	input.ProtoFile[2].Service = nil
	input.ProtoFile[1].MessageType[0].Field[0].Options = nil
	gen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	if err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleBase"}); err != nil {
		t.Fatal(err)
	}
	got := gen.Response().File[0].GetContent()
	if strings.Contains(got, "external.v1.Valid.Child") ||
		!strings.Contains(got, "meta def _root_.ExampleValid.nested_service.Imported.external.v1.Child.schemaValue") ||
		!strings.Contains(got, "RootRequest.schema_preserves") {
		t.Fatal("base-only import must have its own observation and no dependency on an external Valid module")
	}
}

func TestImportedValidatorUsesItsOwnBaseObservations(t *testing.T) {
	input := localInputWithExternalConstrainedChildRequest(t).Request
	principal, child, root := input.ProtoFile[0], input.ProtoFile[1], input.ProtoFile[2]
	root.Service = nil
	child.Dependency = []string{principal.GetName()}
	options := &descriptorpb.FieldOptions{}
	proto.SetExtension(options, validatepb.E_Field, validatepb.FieldRules_builder{
		CelExpression: []string{"this.id > 0u"},
	}.Build())
	child.MessageType[0].Field = append(child.MessageType[0].Field, &descriptorpb.FieldDescriptorProto{
		Name: proto.String("owner"), Number: proto.Int32(2), Type: descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(),
		TypeName: proto.String(".pb64.authz.v1.Principal"), Options: options,
	})
	input.FileToGenerate = []string{child.GetName()}
	depGen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	if err := Generate(depGen, Config{Prefix: "ExternalValid", BasePrefix: "ExternalBase", EmitMetadata: true}); err != nil {
		t.Fatal(err)
	}
	var modules map[string]DepModule
	outputs := depGen.Response().File
	if len(outputs) != 2 || outputs[1].GetName() != "schema.json" {
		t.Fatal("missing schema metadata")
	}
	if err := json.Unmarshal([]byte(outputs[1].GetContent()), &modules); err != nil {
		t.Fatal(err)
	}
	root.MessageType[0].Options = &descriptorpb.MessageOptions{}
	proto.SetExtension(root.MessageType[0].Options, validatepb.E_Message, validatepb.MessageRules_builder{
		CelExpression: []string{"this.child.owner.id != 42u"},
	}.Build())
	input.FileToGenerate = []string{root.GetName()}
	for _, covered := range []bool{false, true} {
		if covered {
			modules[principal.GetName()] = DepModule{Base: "PrincipalBase", Valid: "PrincipalValid"}
		}
		gen, err := (protogen.Options{}).New(input)
		if err != nil {
			t.Fatal(err)
		}
		if err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleBase", DepModules: modules}); err != nil {
			t.Fatal(err)
		}
		code := gen.Response().File[0].GetContent()
		const local = "meta local instance _root_.ExampleValid.nested_service.Imported.pb64.authz.v1.Principal.schemaReflect"
		if strings.Contains(code, local) == covered {
			t.Fatalf("principal covered=%v: expected a local Reflect instance only for a base-only import", covered)
		}
		const defaults = ".Imported.pb64.authz.v1.Principal.SchemaDefaults native]"
		if !strings.Contains(code, "[_root_.ExternalValid.child"+defaults) ||
			!strings.Contains(code, "_root_.ExternalValid.child.Imported.pb64.authz.v1.Principal.schemaSelect1") ||
			strings.Contains(code, "[_root_.ExampleValid.nested_service"+defaults) ||
			strings.Contains(code, "[_root_.pb64.authz.v1.Valid.Principal.SchemaDefaults native]") {
			t.Fatalf("principal covered=%v: the child's proof requires only its own observation", covered)
		}
	}
}

func TestTransitiveObservationImports(t *testing.T) {
	input := localInputWithExternalConstrainedChildRequest(t).Request
	principal, child, root := input.ProtoFile[0], input.ProtoFile[1], input.ProtoFile[2]
	root.Service, root.Dependency = nil, []string{child.GetName()}
	child.Dependency = []string{principal.GetName()}
	child.MessageType[0].Field = []*descriptorpb.FieldDescriptorProto{{
		Name: proto.String("owner"), Number: proto.Int32(1), Type: descriptorpb.FieldDescriptorProto_TYPE_MESSAGE.Enum(),
		TypeName: proto.String(".pb64.authz.v1.Principal"),
	}}
	gen, err := (protogen.Options{}).New(input)
	if err != nil {
		t.Fatal(err)
	}
	cfg := Config{Prefix: "ExampleValid", BasePrefix: "ExampleBase", DepModules: map[string]DepModule{
		principal.GetName(): {Base: "PrincipalBase", Valid: "PrincipalValid"},
	}}
	if err := Generate(gen, cfg); err != nil {
		t.Fatal(err)
	}
	got := gen.Response().File[0].GetContent()
	if !strings.Contains(got, "pb64.authz.v1.Valid.Principal.schemaValue") ||
		strings.Count(got, "public import PrincipalValid.principal\n") != 1 {
		t.Fatal("the base-only child observation must import the owner's validator once")
	}
}

func TestImplicitFloatPresence(t *testing.T) {
	for _, kind := range []descriptorpb.FieldDescriptorProto_Type{
		descriptorpb.FieldDescriptorProto_TYPE_FLOAT, descriptorpb.FieldDescriptorProto_TYPE_DOUBLE,
	} {
		request := authzTestRequest(t, nil, false, false).Request
		msg := request.ProtoFile[1].MessageType[0]
		msg.Field, msg.NestedType = msg.Field[:1], nil
		msg.Field[0].Name, msg.Field[0].Type = proto.String("reading"), kind.Enum()
		const expr = "has(this.reading)"
		msg.Options = &descriptorpb.MessageOptions{}
		proto.SetExtension(msg.Options, validatepb.E_Message, validatepb.MessageRules_builder{
			CelExpression: []string{expr},
		}.Build())
		gen, err := (protogen.Options{}).New(request)
		if err != nil {
			t.Fatal(err)
		}
		message := gen.Files[1].Messages[0]
		input := dynamicpb.NewMessage(message.Desc)
		env, err := cel.NewEnv(cel.Types(input), cel.Variable("this", cel.ObjectType(string(message.Desc.FullName()))))
		if err != nil {
			t.Fatal(err)
		}
		checked, issues := env.Compile(expr)
		if issues.Err() != nil {
			t.Fatal(issues.Err())
		}
		program, err := env.Program(checked)
		if err != nil {
			t.Fatal(err)
		}
		field := message.Fields[0].Desc
		for _, number := range []float64{0, math.Copysign(0, -1), 1, math.NaN()} {
			value := protoreflect.ValueOfFloat64(number)
			if kind == descriptorpb.FieldDescriptorProto_TYPE_FLOAT {
				value = protoreflect.ValueOfFloat32(float32(number))
			}
			input.Set(field, value)
			want := math.Float64bits(number) != 0
			got, _, err := program.Eval(map[string]any{"this": input})
			if err != nil || input.Has(field) != want || got != types.Bool(want) {
				t.Fatalf("%v %v: reflection=%v CEL=%v error=%v, want %v", kind, number, input.Has(field), got, err, want)
			}
		}
		if err := Generate(gen, Config{Prefix: "ExampleValid", BasePrefix: "ExampleBase"}); err != nil {
			t.Fatal(err)
		}
		code := gen.Response().File[0].GetContent()
		for _, expected := range []string{`("reading", (value.reading.toBits != 0),`, "(reading.toBits != 0)"} {
			if !strings.Contains(code, expected) {
				t.Errorf("%v: missing %s", kind, expected)
			}
		}
	}
}

func TestDescriptorFloatBits(t *testing.T) {
	for _, bits := range []uint64{0x7ff0000000000000, 0xfff0000000000000, 0xfff8000000000042} {
		value := math.Float64frombits(bits)
		rules := validatepb.FieldRules_builder{Double: validatepb.DoubleRules_builder{Gt: &value}.Build()}.Build()
		lowered, err := lowerStandard(nil, rules)
		if err != nil || len(lowered) != 1 {
			t.Fatalf("lower double.gt: %v, %v", lowered, err)
		}
		if strings.Contains(lowered[0].message, "Float.ofBits") {
			t.Fatalf("Lean term in violation: %s", lowered[0].message)
		}
		lean, _, err := (&fileGen{}).renderRule(lowered[0], "reading")
		if err != nil || lean != "reading > (Float.ofBits "+rawDouble(protoreflect.ValueOfFloat64(value))+")" {
			t.Fatalf("incorrect double.gt: %s, %v", lean, err)
		}
	}
}

func TestFormatEmptyIDs(t *testing.T) {
	for _, tc := range []struct {
		rules   validatepb.StringRules_builder
		emptyID string
	}{
		{validatepb.StringRules_builder{Email: proto.Bool(true)}, "string.email_empty"},
		{validatepb.StringRules_builder{Uri: proto.Bool(true)}, "string.uri_empty"},
		{validatepb.StringRules_builder{UriRef: proto.Bool(true)}, ""},
		{validatepb.StringRules_builder{Ipv6Prefix: proto.Bool(true)}, "string.ipv6_prefix_empty"},
		{validatepb.StringRules_builder{Uuid: proto.Bool(true)}, "string.uuid_empty"},
	} {
		lowered, err := lowerString(tc.rules.Build())
		if err != nil || len(lowered) != 1 || lowered[0].emptyID != tc.emptyID {
			t.Errorf("want %q, got %v, %v", tc.emptyID, lowered, err)
		}
	}
}
