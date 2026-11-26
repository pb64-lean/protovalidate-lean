package leanvalidate

// Original descriptor observations are emitted independently of fieldPlan and
// lowerStandard. The Lean certificates compare these source observations with
// the actual generated predicates; this file does not infer source meaning
// from the lowered CEL strings.

import (
	"fmt"
	"math"
	"slices"
	"sort"
	"strconv"
	"strings"

	validatepb "buf.build/gen/go/bufbuild/protovalidate/protocolbuffers/go/buf/validate"
	"google.golang.org/protobuf/compiler/protogen"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"google.golang.org/protobuf/types/descriptorpb"

	"github.com/petersonbill64/protovalidate-lean/celtolean"
)

const schemaNS = "_root_.Protovalidate.Schema"
const sourceNS = "_root_.Cel.Source"

func schemaString(value string) string { return strconv.Quote(value) }

func schemaKind(field protoreflect.FieldDescriptor) string {
	switch field.Kind() {
	case protoreflect.MessageKind:
		return ".message " + schemaString(string(field.Message().FullName()))
	case protoreflect.EnumKind:
		return ".enumeration " + schemaString(string(field.Enum().FullName()))
	default:
		return "." + field.Kind().String()
	}
}

func schemaField(field *protogen.Field) string {
	desc := field.Desc
	opts, _ := desc.Options().(*descriptorpb.FieldOptions)
	rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
	cardinality := ".singular"
	if desc.IsMap() {
		cardinality = ".map (" + schemaKind(desc.MapKey()) + ") (" + schemaKind(desc.MapValue()) + ")"
	} else if desc.IsList() {
		cardinality = ".repeated"
	}
	oneof := "none"
	if group := desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
		oneof = "some " + schemaString(string(group.Name()))
	}
	ignore := ".unspecified"
	switch rules.GetIgnore() {
	case validatepb.Ignore_IGNORE_IF_ZERO_VALUE:
		ignore = ".ifZeroValue"
	case validatepb.Ignore_IGNORE_ALWAYS:
		ignore = ".always"
	}
	return fmt.Sprintf("{ number := %d, name := %s, kind := %s, cardinality := %s, hasPresence := %t, oneof := %s, required := %t, ignore := %s, ignoreSpecified := %t }",
		desc.Number(), schemaString(string(desc.Name())), schemaKind(desc), cardinality,
		desc.HasPresence(), oneof, rules.GetRequired(), ignore, rules.HasIgnore())
}

func schemaDefault(field protoreflect.FieldDescriptor) string {
	if field.IsMap() {
		return ".map []"
	}
	if field.IsList() {
		return ".list []"
	}
	switch field.Kind() {
	case protoreflect.MessageKind:
		switch field.Message().FullName() {
		case "google.protobuf.Timestamp":
			return ".timestamp 0"
		case "google.protobuf.Duration":
			return ".duration 0"
		default:
			return ".defaultObject " + schemaString(string(field.Message().FullName()))
		}
	case protoreflect.BoolKind:
		return ".boolean false"
	case protoreflect.StringKind:
		return `.string ""`
	case protoreflect.BytesKind:
		return ".bytes []"
	case protoreflect.FloatKind, protoreflect.DoubleKind:
		return ".double 0"
	case protoreflect.Uint32Kind, protoreflect.Uint64Kind, protoreflect.Fixed32Kind, protoreflect.Fixed64Kind:
		return ".unsigned 0"
	default:
		return ".signed 0"
	}
}

func schemaScalar(field *protogen.Field, value string) string {
	value = "(" + value + ")"
	switch field.Desc.Kind() {
	case protoreflect.MessageKind:
		switch field.Message.Desc.FullName() {
		case "google.protobuf.Timestamp":
			return ".timestamp " + value + ".toTotalNanos"
		case "google.protobuf.Duration":
			return ".duration " + value + ".toTotalNanos"
		default:
			return strings.TrimPrefix(validQualified(field.Message), "_root_.") + ".schemaValue " + value
		}
	case protoreflect.EnumKind:
		return ".signed " + value + ".toInt32.toInt"
	default:
		return sourceNS + ".reflect " + value
	}
}

func schemaContents(field *protogen.Field, value string) string {
	if field.Desc.IsMap() {
		key, item := field.Message.Fields[0], field.Message.Fields[1]
		if schemaRecursiveField(field) {
			value += ".entries"
			return ".map (" + value + ".toList.attach.map fun entry => (" + schemaScalar(key, "entry.val.1") + ", " + schemaScalar(item, "entry.val.2") + "))"
		}
		return ".map (" + value + ".toList.map fun entry => (" + schemaScalar(key, "entry.1") + ", " + schemaScalar(item, "entry.2") + "))"
	}
	if field.Desc.IsList() {
		if schemaRecursiveField(field) {
			return ".list (" + value + ".toList.attach.map fun item => " + schemaScalar(field, "item.val") + ")"
		}
		return ".list (" + value + ".toList.map fun item => " + schemaScalar(field, "item") + ")"
	}
	return schemaScalar(field, value)
}

func schemaRecursiveField(field *protogen.Field) bool {
	parent := field.Desc.ContainingMessage().FullName()
	seen := map[protoreflect.FullName]bool{}
	var reaches func(*protogen.Message) bool
	reaches = func(message *protogen.Message) bool {
		if message == nil {
			return false
		}
		if message.Desc.FullName() == parent {
			return true
		}
		if seen[message.Desc.FullName()] {
			return false
		}
		seen[message.Desc.FullName()] = true
		for _, child := range message.Fields {
			if reaches(fieldMessage(child)) {
				return true
			}
		}
		return false
	}
	return reaches(fieldMessage(field))
}

func rawOption(message protoreflect.Message, name string, render func(protoreflect.Value) string) string {
	field := message.Descriptor().Fields().ByName(protoreflect.Name(name))
	if field == nil || !message.Has(field) {
		return "none"
	}
	return "some (" + render(message.Get(field)) + ")"
}

func rawList(message protoreflect.Message, name string, render func(protoreflect.Value) string) string {
	field := message.Descriptor().Fields().ByName(protoreflect.Name(name))
	if field == nil {
		return "[]"
	}
	values := message.Get(field).List()
	parts := make([]string, values.Len())
	for index := range parts {
		parts[index] = render(values.Get(index))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func rawSigned(value protoreflect.Value) string {
	return "(" + strconv.FormatInt(value.Int(), 10) + ")"
}
func rawUnsigned(value protoreflect.Value) string { return strconv.FormatUint(value.Uint(), 10) }
func rawDouble(value protoreflect.Value) string {
	return fmt.Sprintf("0x%016x", math.Float64bits(value.Float()))
}
func rawText(value protoreflect.Value) string { return schemaString(value.String()) }
func rawBytes(value protoreflect.Value) string {
	data := value.Bytes()
	parts := make([]string, len(data))
	for index, b := range data {
		parts[index] = strconv.FormatUint(uint64(b), 10)
	}
	return "(ByteArray.mk #[" + strings.Join(parts, ", ") + "]).toList"
}
func rawTime(value protoreflect.Value) string {
	message := value.Message()
	seconds := message.Get(message.Descriptor().Fields().ByName("seconds")).Int()
	nanos := message.Get(message.Descriptor().Fields().ByName("nanos")).Int()
	return fmt.Sprintf("((%d : Int) * 1000000000 + (%d))", seconds, nanos)
}

func rawNumeric(message protoreflect.Message, render func(protoreflect.Value) string) string {
	bound := func(strict, inclusive string) string {
		for _, name := range []string{strict, inclusive} {
			field := message.Descriptor().Fields().ByName(protoreflect.Name(name))
			if field != nil && message.Has(field) {
				return fmt.Sprintf("some { value := %s, inclusive := %t }", render(message.Get(field)), name == inclusive)
			}
		}
		return "none"
	}
	return fmt.Sprintf("{ constant := %s, lower := %s, upper := %s, inside := %s, outside := %s }",
		rawOption(message, "const", render), bound("gt", "gte"), bound("lt", "lte"),
		rawList(message, "in", render), rawList(message, "not_in", render))
}

func rawLength(message protoreflect.Message, exact, minimum, maximum string) string {
	return fmt.Sprintf("{ exact := %s, minimum := %s, maximum := %s }",
		rawOption(message, exact, rawUnsigned), rawOption(message, minimum, rawUnsigned), rawOption(message, maximum, rawUnsigned))
}

// schemaStandard reads the raw standard-rule oneof and constants, without
// calling lowerStandard, renderRule, numeric orientation helpers, or CEL.
func schemaStandard(field *protogen.Field, rules *validatepb.FieldRules) (string, error) {
	message := rules.ProtoReflect()
	for _, name := range []string{"float", "double", "int32", "int64", "uint32", "uint64", "sint32", "sint64", "fixed32", "fixed64", "sfixed32", "sfixed64", "bool", "string", "bytes", "enum", "repeated", "map", "timestamp", "duration", "any", "field_mask"} {
		entry := message.Descriptor().Fields().ByName(protoreflect.Name(name))
		if entry == nil || !message.Has(entry) {
			continue
		}
		raw := message.Get(entry).Message()
		switch name {
		case "int32", "int64", "sint32", "sint64", "sfixed32", "sfixed64":
			return "some (.signed " + rawNumeric(raw, rawSigned) + ")", nil
		case "uint32", "uint64", "fixed32", "fixed64":
			return "some (.unsigned " + rawNumeric(raw, rawUnsigned) + ")", nil
		case "float", "double":
			finite := raw.Get(raw.Descriptor().Fields().ByName("finite")).Bool()
			return fmt.Sprintf("some (.double %s %t)", rawNumeric(raw, rawDouble), finite), nil
		case "bool":
			return "some (.boolean (" + rawOption(raw, "const", func(v protoreflect.Value) string { return strconv.FormatBool(v.Bool()) }) + "))", nil
		case "timestamp", "duration":
			return "some (." + name + " " + rawNumeric(raw, rawTime) + ")", nil
		case "enum":
			if field.Enum == nil {
				return "", fmt.Errorf("schema enum annotation on a non-enum descriptor")
			}
			var declared []string
			for index := 0; index < field.Enum.Desc.Values().Len(); index++ {
				declared = append(declared, fmt.Sprintf("(%d)", field.Enum.Desc.Values().Get(index).Number()))
			}
			return fmt.Sprintf("some (.enumeration { constant := %s, definedOnly := %t, declaredNumbers := [%s], inside := %s, outside := %s })",
				rawOption(raw, "const", rawSigned), rules.GetEnum().GetDefinedOnly(), strings.Join(declared, ", "),
				rawList(raw, "in", rawSigned), rawList(raw, "not_in", rawSigned)), nil
		case "repeated":
			return fmt.Sprintf("some (.repeated %s %t)", rawLength(raw, "", "min_items", "max_items"), rules.GetRepeated().GetUnique()), nil
		case "map":
			return "some (.map " + rawLength(raw, "", "min_pairs", "max_pairs") + ")", nil
		case "bytes":
			return fmt.Sprintf("some (.bytes { constant := %s, length := %s, startsWith := %s, endsWith := %s, contains := %s, inside := %s, outside := %s })",
				rawOption(raw, "const", rawBytes), rawLength(raw, "len", "min_len", "max_len"),
				rawOption(raw, "prefix", rawBytes), rawOption(raw, "suffix", rawBytes), rawOption(raw, "contains", rawBytes),
				rawList(raw, "in", rawBytes), rawList(raw, "not_in", rawBytes)), nil
		case "string":
			formats := map[string]string{"email": "email", "hostname": "hostname", "ip": "ip", "ipv4": "ipv4", "ipv6": "ipv6", "uri": "uri", "uri_ref": "uriReference", "address": "address", "uuid": "uuid", "tuuid": "trimmedUuid", "ip_with_prefixlen": "ipWithPrefix", "ipv4_with_prefixlen": "ipv4WithPrefix", "ipv6_with_prefixlen": "ipv6WithPrefix", "ip_prefix": "ipPrefix", "ipv4_prefix": "ipv4Prefix", "ipv6_prefix": "ipv6Prefix", "host_and_port": "hostAndPort"}
			format := "none"
			if group := raw.Descriptor().Oneofs().ByName("well_known"); group != nil {
				if chosen := raw.WhichOneof(group); chosen != nil {
					variant, ok := formats[string(chosen.Name())]
					if !ok {
						return "", fmt.Errorf("unsupported original string format %s", chosen.Name())
					}
					if raw.Get(chosen).Bool() {
						format = "some ." + variant
					}
				}
			}
			return fmt.Sprintf("some (.string { constant := %s, characters := %s, bytes := %s, pattern := %s, startsWith := %s, endsWith := %s, contains := %s, notContains := %s, inside := %s, outside := %s, format := %s })",
				rawOption(raw, "const", rawText), rawLength(raw, "len", "min_len", "max_len"), rawLength(raw, "len_bytes", "min_bytes", "max_bytes"),
				rawOption(raw, "pattern", rawText), rawOption(raw, "prefix", rawText), rawOption(raw, "suffix", rawText),
				rawOption(raw, "contains", rawText), rawOption(raw, "not_contains", rawText),
				rawList(raw, "in", rawText), rawList(raw, "not_in", rawText), format), nil
		default:
			return "", fmt.Errorf("unsupported original standard annotation %s", name)
		}
	}
	return "none", nil
}

func schemaAnd(parts []string) string {
	result := ".pass"
	for index := len(parts) - 1; index >= 0; index-- {
		result = ".and (" + parts[index] + ") (" + result + ")"
	}
	return result
}

func schemaCEL(rule *validatepb.Rule) (string, error) {
	source, err := celtolean.DescribeSource(rule.GetExpression())
	if err != nil {
		return "", err
	}
	return fmt.Sprintf(".atom (.cel { original := %s, expression := %s, depth := %d })",
		schemaString(source.Original), source.Expr, source.Depth), nil
}

func schemaIgnore(ignore validatepb.Ignore) string {
	switch ignore {
	case validatepb.Ignore_IGNORE_ALWAYS:
		return ".always"
	case validatepb.Ignore_IGNORE_IF_ZERO_VALUE:
		return ".ifZeroValue"
	default:
		return ".unspecified"
	}
}

func (fg *fileGen) schemaContentsRules(field *protogen.Field, rules *validatepb.FieldRules, item bool) (string, error) {
	if rules.GetIgnore() == validatepb.Ignore_IGNORE_ALWAYS {
		return ".pass", nil
	}
	standard, err := schemaStandard(field, rules)
	if err != nil {
		return "", err
	}
	var parts []string
	if standard != "none" {
		parts = append(parts, "match ("+standard+" : Option "+schemaNS+".Standard) with | none => .pass | some standard => .atom (.standard standard)")
	}
	for _, rule := range withBareExpressions(rules.GetCel(), rules.GetCelExpression()) {
		cel, err := schemaCEL(rule)
		if err != nil {
			return "", err
		}
		parts = append(parts, cel)
	}
	if field.Desc.IsMap() && !item {
		for index, name := range []string{"keys", "values"} {
			inner := rules.GetMap().GetKeys()
			if index == 1 {
				inner = rules.GetMap().GetValues()
			}
			contents, err := fg.schemaContentsRules(field.Message.Fields[index], inner, true)
			if err != nil {
				return "", err
			}
			parts = append(parts, fmt.Sprintf(".%s (.item %s %t (%s))", name, schemaIgnore(inner.GetIgnore()), inner.GetRequired(), contents))
		}
	} else if field.Desc.IsList() && !item {
		inner := rules.GetRepeated().GetItems()
		contents, err := fg.schemaContentsRules(field, inner, true)
		if err != nil {
			return "", err
		}
		parts = append(parts, fmt.Sprintf(".each (.item %s %t (%s))", schemaIgnore(inner.GetIgnore()), inner.GetRequired(), contents))
	} else if field.Message != nil {
		if child := fg.msgs[field.Message.Desc.FullName()]; child != nil && child.needsValid {
			parts = append(parts, validQualified(child.msg)+".schemaRules")
		}
	}
	return schemaAnd(parts), nil
}

func (fg *fileGen) emitSchemaRules(w *strings.Builder, message *protogen.Message) error {
	qualified := validQualified(message)
	opts, _ := message.Desc.Options().(*descriptorpb.MessageOptions)
	annotation, _ := proto.GetExtension(opts, validatepb.E_Message).(*validatepb.MessageRules)
	var members []string
	var parts []string
	for _, rule := range annotation.GetOneof() {
		var names []string
		for _, field := range rule.GetFields() {
			names = append(names, schemaString(field))
			members = append(members, schemaString(field))
		}
		parts = append(parts, fmt.Sprintf(".oneof [%s] %t", strings.Join(names, ", "), rule.GetRequired()))
	}
	for _, oneof := range message.Oneofs {
		if oneof.Desc.IsSynthetic() {
			continue
		}
		var names []string
		for _, field := range oneof.Fields {
			names = append(names, schemaString(string(field.Desc.Name())))
		}
		parts = append(parts, fmt.Sprintf(".oneof [%s] %t", strings.Join(names, ", "), oneofRequired(oneof)))
	}
	for _, field := range message.Fields {
		opts, _ := field.Desc.Options().(*descriptorpb.FieldOptions)
		rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
		contents, err := fg.schemaContentsRules(field, rules, false)
		if err != nil {
			return fmt.Errorf("field %s: %w", field.Desc.FullName(), err)
		}
		parts = append(parts, fmt.Sprintf(".field (%s.schemaField%d.inMessageOneof [%s]) (%s)",
			qualified, field.Desc.Number(), strings.Join(members, ", "), contents))
	}
	for _, rule := range withBareExpressions(annotation.GetCel(), annotation.GetCelExpression()) {
		cel, err := schemaCEL(rule)
		if err != nil {
			return err
		}
		parts = append(parts, cel)
	}
	fmt.Fprintf(w, "@[expose] meta def %s.schemaRules : %s.MessageRules :=\n  .message %s (%s)\n\n",
		qualified, schemaNS, schemaString(string(message.Desc.FullName())), schemaAnd(parts))
	return nil
}

func schemaRecursive(message *protogen.Message) bool {
	seen := map[protoreflect.FullName]bool{}
	var visit func(*protogen.Message) bool
	visit = func(current *protogen.Message) bool {
		if seen[current.Desc.FullName()] {
			return false
		}
		seen[current.Desc.FullName()] = true
		for _, field := range current.Fields {
			child := fieldMessage(field)
			if child == nil || child.Desc.ParentFile().Path() != message.Desc.ParentFile().Path() {
				continue
			}
			if child.Desc.FullName() == message.Desc.FullName() || visit(child) {
				return true
			}
		}
		return false
	}
	return visit(message)
}

func (fg *fileGen) schemaScalarProofField(field *protogen.Field) bool {
	opts, _ := field.Desc.Options().(*descriptorpb.FieldOptions)
	rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
	return fg.schemaScalarProofContents(field, rules, false)
}

func (fg *fileGen) schemaScalarProofContents(field *protogen.Field, rules *validatepb.FieldRules, item bool) bool {
	if rules.GetIgnore() == validatepb.Ignore_IGNORE_ALWAYS {
		return true
	}
	if field.Desc.IsMap() && !item {
		return fg.schemaScalarProofContents(field.Message.Fields[0], rules.GetMap().GetKeys(), true) &&
			fg.schemaScalarProofContents(field.Message.Fields[1], rules.GetMap().GetValues(), true)
	}
	if field.Desc.IsList() && !item {
		return fg.schemaScalarProofContents(field, rules.GetRepeated().GetItems(), true)
	}
	switch field.Desc.Kind() {
	case protoreflect.Int32Kind, protoreflect.Int64Kind, protoreflect.Sint32Kind,
		protoreflect.Sint64Kind, protoreflect.Sfixed32Kind, protoreflect.Sfixed64Kind,
		protoreflect.Uint32Kind, protoreflect.Uint64Kind, protoreflect.Fixed32Kind,
		protoreflect.Fixed64Kind, protoreflect.BoolKind, protoreflect.EnumKind, protoreflect.BytesKind,
		protoreflect.FloatKind, protoreflect.DoubleKind:
	case protoreflect.StringKind:
	case protoreflect.MessageKind:
		if child := fg.msgs[field.Message.Desc.FullName()]; child != nil && child.needsValid {
			return fg.schemaScalarProofMessage(child.msg)
		}
	default:
		return false
	}
	return true
}

func schemaRecognizerRules(rules *validatepb.FieldRules) bool {
	if repeated := rules.GetRepeated(); repeated != nil && schemaRecognizerRules(repeated.GetItems()) {
		return true
	}
	if mapping := rules.GetMap(); mapping != nil &&
		(schemaRecognizerRules(mapping.GetKeys()) || schemaRecognizerRules(mapping.GetValues())) {
		return true
	}
	str := rules.GetString()
	if str.HasPattern() {
		return true
	}
	message := str.ProtoReflect()
	selected := message.WhichOneof(message.Descriptor().Oneofs().ByName("well_known"))
	return selected != nil && message.Get(selected).Bool()
}

func schemaFloatingRules(rules *validatepb.FieldRules) bool {
	if rules.GetFloat() != nil || rules.GetDouble() != nil {
		return true
	}
	if repeated := rules.GetRepeated(); repeated != nil && schemaFloatingRules(repeated.GetItems()) {
		return true
	}
	return rules.GetMap() != nil &&
		(schemaFloatingRules(rules.GetMap().GetKeys()) || schemaFloatingRules(rules.GetMap().GetValues()))
}

func schemaFieldFloating(field *protogen.Field, rules *validatepb.FieldRules) bool {
	return schemaFloatingRules(rules) || ((field.Desc.Kind() == protoreflect.FloatKind || field.Desc.Kind() == protoreflect.DoubleKind) && rules.GetRepeated().GetUnique())
}

func schemaNestedIncluded(field *protogen.Field, rules *validatepb.FieldRules) bool {
	if rules.GetIgnore() == validatepb.Ignore_IGNORE_ALWAYS {
		return false
	}
	if field.Desc.IsMap() {
		return rules.GetMap().GetValues().GetIgnore() != validatepb.Ignore_IGNORE_ALWAYS
	}
	if field.Desc.IsList() {
		return rules.GetRepeated().GetItems().GetIgnore() != validatepb.Ignore_IGNORE_ALWAYS
	}
	return true
}

func schemaFloatingEvidence(w *strings.Builder, rules *validatepb.FieldRules, indent string) {
	if repeated := rules.GetRepeated(); repeated != nil {
		schemaFloatingEvidence(w, repeated.GetItems(), indent)
	}
	if mapping := rules.GetMap(); mapping != nil {
		schemaFloatingEvidence(w, mapping.GetKeys(), indent)
		schemaFloatingEvidence(w, mapping.GetValues(), indent)
	}
	var raw protoreflect.Message
	if rules.GetFloat() != nil {
		raw = rules.GetFloat().ProtoReflect()
	} else if rules.GetDouble() != nil {
		raw = rules.GetDouble().ProtoReflect()
	} else {
		return
	}
	var lower, upper *float64
	for _, name := range []string{"gt", "gte", "lt", "lte"} {
		field := raw.Descriptor().Fields().ByName(protoreflect.Name(name))
		if field != nil && raw.Has(field) {
			value := raw.Get(field).Float()
			if strings.HasPrefix(name, "g") {
				lower = &value
			} else {
				upper = &value
			}
		}
	}
	if lower != nil && upper != nil {
		fmt.Fprintf(w, "%sset_option maxRecDepth 8192 in\n%sset_option exponentiation.threshold 2048 in\n", indent, indent)
		fmt.Fprintf(w, "%shave boundOrder : (%s.Primitives.ofCel native).doubleOrder.less 0x%016x 0x%016x = %t := by\n", indent, schemaNS, math.Float64bits(*lower), math.Float64bits(*upper), *lower < *upper)
		fmt.Fprintf(w, "%s  change (match (%s.Primitives.doubleNumber 0x%016x).compare (%s.Primitives.doubleNumber 0x%016x) with | .ok .lt => true | _ => false) = %t\n", indent, sourceNS, math.Float64bits(*lower), sourceNS, math.Float64bits(*upper), *lower < *upper)
		fmt.Fprintf(w, "%s  decide +kernel\n", indent)
	}
}

func schemaMessageRecognizers(message *protogen.Message) bool {
	seen := map[protoreflect.FullName]bool{}
	var visit func(*protogen.Message) bool
	visit = func(current *protogen.Message) bool {
		if current == nil || seen[current.Desc.FullName()] {
			return false
		}
		seen[current.Desc.FullName()] = true
		for _, field := range current.Fields {
			opts, _ := field.Desc.Options().(*descriptorpb.FieldOptions)
			rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
			if rules.GetIgnore() != validatepb.Ignore_IGNORE_ALWAYS && (schemaRecognizerRules(rules) || (schemaNestedIncluded(field, rules) && visit(fieldMessage(field)))) {
				return true
			}
		}
		return false
	}
	return visit(message)
}

func (fg *fileGen) schemaMessageRequirements(message *protogen.Message) ([]string, error) {
	seen := map[protoreflect.FullName]bool{}
	var requirements []string
	var visit func(*protogen.Message) error
	visit = func(current *protogen.Message) error {
		if current == nil || seen[current.Desc.FullName()] {
			return nil
		}
		seen[current.Desc.FullName()] = true
		certificates, err := schemaMessageCELCertificates(current)
		if err != nil {
			return err
		}
		requirements = append(requirements, schemaCertificateRequirements(certificates)...)
		for _, field := range current.Fields {
			opts, _ := field.Desc.Options().(*descriptorpb.FieldOptions)
			rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
			if rules.GetIgnore() == validatepb.Ignore_IGNORE_ALWAYS {
				continue
			}
			if schemaFieldFloating(field, rules) {
				requirements = append(requirements, sourceNS+".Compiler.Floating native", sourceNS+".Compiler.FloatingClassification")
			}
			certificates, err := schemaCELCertificates(field, rules)
			if err != nil {
				return err
			}
			requirements = append(requirements, schemaCertificateRequirements(certificates)...)
			if child := fieldMessage(field); child != nil && schemaNestedIncluded(field, rules) {
				if info := fg.msgs[child.Desc.FullName()]; info != nil && info.needsValid {
					if err := visit(child); err != nil {
						return err
					}
				}
			}
		}
		return nil
	}
	err := visit(message)
	return requirements, err
}

func schemaRecognizerUnfold() []string {
	return []string{schemaNS + ".Primitives.ofCel", "recognized.email", "recognized.hostname", "recognized.uri", "recognized.uriReference", "recognized.ip", "recognized.ipPrefix", "recognized.hostAndPort", "recognized.regex", "Cel.contains", "Cel.Contains.contains"}
}

func schemaRegexEvidence(w *strings.Builder, rules *validatepb.FieldRules, indent string) {
	if repeated := rules.GetRepeated(); repeated != nil {
		schemaRegexEvidence(w, repeated.GetItems(), indent)
	}
	if mapping := rules.GetMap(); mapping != nil {
		schemaRegexEvidence(w, mapping.GetKeys(), indent)
		schemaRegexEvidence(w, mapping.GetValues(), indent)
	}
	var patterns []string
	str := rules.GetString()
	if str.HasPattern() {
		patterns = append(patterns, str.GetPattern())
	}
	if str.GetUuid() {
		patterns = append(patterns, celtolean.UUIDPattern)
	}
	if str.GetTuuid() {
		patterns = append(patterns, celtolean.TUUIDPattern)
	}
	for index, pattern := range patterns {
		fmt.Fprintf(w, "%shave pattern%d : Cel.Regex.accepts %s = true := by decide +kernel\n", indent, index, schemaString(pattern))
	}
}

func (fg *fileGen) schemaScalarProofMessage(message *protogen.Message) bool {
	for _, field := range message.Fields {
		if !fg.schemaScalarProofField(field) {
			return false
		}
	}
	return true
}

func schemaScalarUnfold() []string {
	var unfold []string
	for _, name := range []string{"MessageRules.Accepts", "Rules.Accepts", "Field.inMessageOneof", "Field.Accepts", "IsZero", "Annotation.Accepts", "Standard.accepts_signed", "Standard.accepts_unsigned", "Standard.accepts_boolean", "Standard.accepts_string", "Standard.accepts_enumeration", "Standard.accepts_bytes", "Standard.accepts_repeated", "Standard.accepts_map", "Standard.accepts_double", "EnumRules.Accepts", "StringRules.Accepts", "BytesRules.Accepts", "LengthRules.Accepts", "NumericRules.Accepts", "NumericRules.rangeHolds", "NumericRules.lowerHolds", "NumericRules.upperHolds", "NumericOrder.int", "NumericOrder.nat"} {
		unfold = append(unfold, schemaNS+"."+name)
	}
	for _, name := range []string{"Value.field?", "reflect", "Reflect.reflect"} {
		unfold = append(unfold, sourceNS+"."+name)
	}
	for _, name := range []string{"signed_equal", "unsigned_equal", "string_equal", "boolean_equal", "bytes_equal", "double_equal"} {
		unfold = append(unfold, schemaNS+".ScalarEquality."+name)
	}
	for _, name := range []string{"Standard.accepts_timestamp", "Standard.accepts_duration", "timestamp_equal", "timestamp_less", "timestamp_lessEqual", "timestamp_constant", "duration_equal", "duration_less", "duration_lessEqual", "duration_constant"} {
		unfold = append(unfold, schemaNS+"."+name)
	}
	unfold = append(unfold, "Cel.uniqueBy", "Cel.containsBy", "Cel.toList", "Cel.CollectionList.toList", "List.pairwise_map")
	return append(unfold, schemaNS+".Primitives.bytesPrefix_observes", schemaNS+".Primitives.bytesSuffix_observes", schemaNS+".Primitives.bytesContains_observes", schemaNS+".hashMap_values", schemaNS+".hashMap_keys", "Std.HashMap.length_toList", "List.forall_mem_map", "Array.mem_toList_iff", "Cel.Source.Primitives.bytes_toList_size", "Cel.Source.Primitives.bytes_toList_injective", "Cel.Source.Primitives.bytes_beq", "Cel.contains", "Cel.Contains.contains", "String.size", "Int32.le_iff_toInt_le", "Int32.lt_iff_toInt_lt", "← Int32.toInt_inj",
		"Int64.le_iff_toInt_le", "Int64.lt_iff_toInt_lt", "← Int64.toInt_inj",
		"UInt32.le_iff_toNat_le", "UInt32.lt_iff_toNat_lt", "← UInt32.toNat_inj",
		"UInt64.le_iff_toNat_le", "UInt64.lt_iff_toNat_lt", "← UInt64.toNat_inj", "Decidable.or_iff_not_imp_left")
}

func schemaStructuralUnfold() []string {
	result := []string{schemaNS + ".MessageRules.Accepts"}
	for _, name := range []string{"and", "atom", "pass", "each", "keys", "values", "item"} {
		result = append(result, schemaNS+".Rules.accepts_"+name)
	}
	return result
}

func (fg *fileGen) emitScalarSchemaFields(w *strings.Builder, message *protogen.Message, fields []*fieldPlan) error {
	opts, _ := message.Desc.Options().(*descriptorpb.MessageOptions)
	annotation, _ := proto.GetExtension(opts, validatepb.E_Message).(*validatepb.MessageRules)
	var members []string
	for _, rule := range annotation.GetOneof() {
		for _, field := range rule.GetFields() {
			members = append(members, schemaString(field))
		}
	}
	for _, field := range fields {
		if !fg.schemaScalarProofField(field.f) {
			return fmt.Errorf("field %s is outside the certified schema fragment", field.f.Desc.FullName())
		}
		qualified := validQualified(message)
		name := fmt.Sprintf("%s.schemaField%d", qualified, field.f.Desc.Number())
		opts, _ := field.f.Desc.Options().(*descriptorpb.FieldOptions)
		rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
		contents, err := fg.schemaContentsRules(field.f, rules, false)
		if err != nil {
			return err
		}
		certificates, err := schemaCELCertificates(field.f, rules)
		if err != nil {
			return err
		}
		valueType := field.thisType
		observed := schemaContents(field.f, "value")
		present := descriptorHasText(field.f.Desc, "value")
		if group := field.f.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
			present = "true"
		}
		predicate := "True"
		if field.constrained() {
			predicate, err = fg.renderProps(field, "value")
			if err != nil {
				return err
			}
		}
		if field.nested != nil && !field.constrained() {
			predicate = validQualified(field.nested.msg) + ".ValidPred value"
			if field.shape == shapeList {
				valueType = "Array " + baseQualified(field.nested.msg.Desc.FullName())
				predicate = "∀ item ∈ value, " + validQualified(field.nested.msg) + ".ValidPred item"
			}
		}
		if field.nested != nil && field.shape == shapeList && field.constrained() {
			valueType = "Array " + baseQualified(field.nested.msg.Desc.FullName())
			predicate = "(∀ item ∈ value, " + validQualified(field.nested.msg) + ".ValidPred item) ∧ (" + predicate + ")"
		}
		if field.shape == shapeOption {
			valueType = "Option (" + valueType + ")"
			present = "value.isSome"
			observed = "(match value with | some item => " + schemaScalar(field.f, "item") + " | none => " + schemaDefault(field.f.Desc) + ")"
			if field.constrained() {
				inner, err := fg.renderProps(field, "item")
				if err != nil {
					return err
				}
				predicate = "∀ item, value = some item → (" + inner + ")"
			} else if field.nested != nil {
				predicate = "∀ item, value = some item → " + validQualified(field.nested.msg) + ".ValidPred item"
			}
			if field.required {
				predicate = "value.isSome ∧ (" + predicate + ")"
			}
		}
		assumptions := ""
		recognizes := schemaRecognizerRules(rules) || (schemaNestedIncluded(field.f, rules) && schemaMessageRecognizers(fieldMessage(field.f)))
		if recognizes {
			assumptions = " (recognized : " + sourceNS + ".Primitives.Recognizers native)"
		}
		if schemaFieldFloating(field.f, rules) {
			assumptions += " [" + sourceNS + ".Compiler.Floating native] [" + sourceNS + ".Compiler.FloatingClassification]"
		}
		requirements := schemaCertificateRequirements(certificates)
		if child := fieldMessage(field.f); child != nil && schemaNestedIncluded(field.f, rules) {
			if info := fg.msgs[child.Desc.FullName()]; info != nil && info.needsValid {
				nestedRequirements, err := fg.schemaMessageRequirements(child)
				if err != nil {
					return err
				}
				requirements = append(requirements, nestedRequirements...)
			}
		}
		for _, requirement := range requirements {
			if !strings.Contains(assumptions, "["+requirement+"]") &&
				!strings.Contains(assumptions, "[_root_."+requirement+"]") {
				assumptions += " [" + requirement + "]"
			}
		}
		fmt.Fprintf(w, "theorem %s_preserves (native : %s.Primitives.Native)%s (value : %s) :\n", name, sourceNS, assumptions, valueType)
		fmt.Fprintf(w, "    (%s) ↔ (%s.inMessageOneof [%s]).Accepts (%s) (%s.MessageRules.Accepts native (%s) (%s)) := by\n", predicate, name, strings.Join(members, ", "), present, schemaNS, contents, observed)
		schemaRegexEvidence(w, rules, "  ")
		schemaFloatingEvidence(w, rules, "  ")
		if field.shape == shapeOption {
			w.WriteString("  cases value\n")
			fmt.Fprintf(w, "  · simp [%s, %s.Field.inMessageOneof, %s.Field.Accepts]\n", name, schemaNS, schemaNS)
			w.WriteString("  rename_i value\n  simp only [Option.some.injEq, forall_eq']\n")
		}
		if field.shape == shapeList || field.shape == shapeMap {
			fmt.Fprintf(w, "  simp only [%s, %s, %s.hashMap_values, %s.hashMap_keys, List.forall_mem_map]\n", name, strings.Join(schemaStructuralUnfold(), ", "), schemaNS, schemaNS)
		}
		if child := fieldMessage(field.f); child != nil && schemaNestedIncluded(field.f, rules) {
			if info := fg.msgs[child.Desc.FullName()]; info != nil && info.needsValid {
				args := ""
				if schemaMessageRecognizers(child) {
					args = " recognized"
				}
				fmt.Fprintf(w, "  have childSchema := %s.schema_preserves native%s\n", validQualified(child), args)
				fmt.Fprintf(w, "  dsimp only [%s.MessageRules.Accepts] at childSchema\n", schemaNS)
				fmt.Fprintf(w, "  all_goals try simp only [%s, ← childSchema]\n", strings.Join(schemaStructuralUnfold(), ", "))
				w.WriteString("  clear childSchema\n")
			}
		}
		if len(certificates) > 0 {
			fmt.Fprintf(w, "  all_goals try dsimp only [%s.reflect, %s.Reflect.reflect]\n", sourceNS, sourceNS)
			lemmas := append(schemaStructuralUnfold(), name, schemaNS+".Field.inMessageOneof", schemaNS+".Field.Accepts", schemaNS+".Annotation.Accepts")
			for index, checked := range certificates {
				proof := fmt.Sprintf("sourceCel%d", index)
				arg := ""
				if checked.valueType == "" {
					arg = " value"
				}
				fmt.Fprintf(w, "  have %s := %s.schemaCel%d%s_preserves native%s\n", proof, qualified, field.f.Desc.Number(), checked.name, arg)
				if checked.valueType == "" {
					observation := schemaContents(field.f, "value")
					if field.shape == shapeOption {
						observation = schemaScalar(field.f, "value")
					}
					fmt.Fprintf(w, "  change (%s) ↔ %s.accepts (%s.eval native %d (%s.Environment.forValue native (%s)) %s) at %s\n", checked.Predicate, sourceNS, sourceNS, checked.Source.Depth, sourceNS, observation, checked.Source.Expr, proof)
				} else {
					fmt.Fprintf(w, "  change ∀ value : %s, (%s) ↔ %s.accepts (%s.eval native %d (%s.Environment.forValue native (%s)) %s) at %s\n", checked.valueType, checked.Predicate, sourceNS, sourceNS, checked.Source.Depth, sourceNS, checked.observed, checked.Source.Expr, proof)
				}
				fmt.Fprintf(w, "  try dsimp only [%s.reflect, %s.Reflect.reflect] at %s\n", sourceNS, sourceNS, proof)
				lemmas = append(lemmas, "← "+proof)
			}
			fmt.Fprintf(w, "  all_goals simp only [%s]\n", strings.Join(lemmas, ", "))
			fmt.Fprintf(w, "  all_goals try dsimp only [%s.reflect, %s.Reflect.reflect]\n", sourceNS, sourceNS)
			fmt.Fprintf(w, "  all_goals try simp only [%s]\n", strings.Join(lemmas, ", "))
			for index := range certificates {
				fmt.Fprintf(w, "  clear sourceCel%d\n", index)
			}
		}
		unfold := append([]string{name}, schemaScalarUnfold()...)
		unfold = append(unfold, "- Std.HashMap.map_fst_toList_eq_keys")
		for _, checked := range certificates {
			unfold = append(unfold, fmt.Sprintf("← %s.schemaCel%d%s_preserves native", qualified, field.f.Desc.Number(), checked.name))
		}
		if schemaRecognizerRules(rules) {
			unfold = append(unfold, schemaRecognizerUnfold()...)
		}
		if schemaFieldFloating(field.f, rules) {
			fmt.Fprintf(w, "  all_goals try simp only [%s.float_isZero native, %s.float32_isZero native]\n", schemaNS, schemaNS)
			for _, name := range []string{"double_equal_right_bits", "double_less_right_bits", "double_less_left_bits", "double_lessEqual_right_bits", "double_lessEqual_left_bits", "double_finite", "float_guard_less", "float_guard_lessEqual", "float_guard_greater", "float_guard_greaterEqual"} {
				unfold = append(unfold, schemaNS+"."+name+" native")
			}
		}
		fmt.Fprintf(w, "  all_goals simp_all [%s]\n", strings.Join(unfold, ", "))
		w.WriteString("  all_goals try simp_all [Protovalidate.Schema.Primitives.ofCel, Protovalidate.Schema.ScalarEquality.signed_equal, Protovalidate.Schema.ScalarEquality.unsigned_equal, Protovalidate.Schema.ScalarEquality.string_equal, Protovalidate.Schema.ScalarEquality.boolean_equal, Protovalidate.Schema.ScalarEquality.bytes_equal, Protovalidate.Schema.ScalarEquality.double_equal, Cel.contains, Cel.Contains.contains]\n")
		w.WriteString("  all_goals try simp_all [and_assoc, and_left_comm, and_comm]\n")
		w.WriteString("  all_goals intros\n  all_goals exact forall_comm\n\n")
	}
	return nil
}

func schemaObservationNames(message *protogen.Message) []string {
	names := []string{sourceNS + ".Environment.forValue"}
	seen := map[protoreflect.FullName]bool{}
	var visit func(*protogen.Message)
	visit = func(current *protogen.Message) {
		if current == nil || seen[current.Desc.FullName()] || strings.HasPrefix(string(current.Desc.FullName()), "google.protobuf.") {
			return
		}
		seen[current.Desc.FullName()] = true
		names = append(names, validQualified(current)+".SchemaDefaults.field", validQualified(current)+".schemaDefaultField")
		for _, field := range current.Fields {
			names = append(names, fmt.Sprintf("%s.schemaHas%d", validQualified(current), field.Desc.Number()))
			names = append(names, fmt.Sprintf("%s.schemaSelect%d", validQualified(current), field.Desc.Number()))
			if field.Desc.Kind() == protoreflect.EnumKind && !field.Desc.IsList() && !field.Desc.IsMap() {
				names = append(names, fmt.Sprintf("%s.SchemaDefaults.enum%d (native := native)", validQualified(current), field.Desc.Number()))
			}
			visit(fieldMessage(field))
		}
	}
	visit(message)
	return names
}

func schemaDirectSelector(field *protogen.Field) bool {
	if field.Desc.IsMap() {
		return false
	}
	return field.Desc.IsList() || field.Desc.Kind() != protoreflect.MessageKind
}

func emitSchemaSelectors(w *strings.Builder, message *protogen.Message) {
	qualified := validQualified(message)
	base := baseQualified(message.Desc.FullName())
	for _, field := range message.Fields {
		name := string(field.Desc.Name())
		access := "value." + celtolean.LeanIdent(name)
		present := descriptorHasText(field.Desc, access)
		if field.Desc.HasPresence() {
			present = access + ".isSome"
		}
		if group := field.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
			access = "value." + celtolean.LeanIdent(string(group.Name()))
			present = access + ".any (· matches ." + celtolean.LeanIdent(name) + " _)"
		}
		fmt.Fprintf(w, "theorem %s.schemaHas%d (native : %s.Primitives.Native) (value : %s) :\n", qualified, field.Desc.Number(), sourceNS, base)
		fmt.Fprintf(w, "    %s.select native (%s.schemaValue value) %s true = .ok (.boolean (%s)) := by\n", sourceNS, qualified, schemaString(name), present)
		fmt.Fprintf(w, "  rw [%s.schemaValue]\n  simp [%s.select, %s.Value.field?, List.find?]\n\n", qualified, sourceNS, sourceNS)
		if !schemaDirectSelector(field) {
			contents := schemaContents(field, access)
			if group := field.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
				contents = "(match " + access + " with | some (." + celtolean.LeanIdent(name) + " item) => " + schemaScalar(field, "item") + " | _ => " + schemaDefault(field.Desc) + ")"
			} else if field.Desc.HasPresence() {
				contents = "(match " + access + " with | some item => " + schemaScalar(field, "item") + " | none => " + schemaDefault(field.Desc) + ")"
			}
			fmt.Fprintf(w, "theorem %s.schemaSelect%d (native : %s.Primitives.Native) (value : %s) :\n", qualified, field.Desc.Number(), sourceNS, base)
			fmt.Fprintf(w, "    %s.select native (%s.schemaValue value) %s false = .ok (%s) := by\n", sourceNS, qualified, schemaString(name), contents)
			fmt.Fprintf(w, "  rw [%s.schemaValue]\n  simp only [%s.select, %s.Value.field?, List.find?, ite_true]\n", qualified, sourceNS, sourceNS)
			if field.Desc.HasPresence() {
				fmt.Fprintf(w, "  all_goals cases %s <;> rfl\n\n", access)
			} else {
				w.WriteString("  all_goals rfl\n\n")
			}
			continue
		}
		view := access
		if group := field.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
			view = "(match " + access + " with | some (." + celtolean.LeanIdent(name) + " item) => item | _ => " + descriptorDefaultText(field.Desc) + ")"
		} else if field.Desc.HasPresence() {
			view = "(" + access + ".getD " + descriptorDefaultText(field.Desc) + ")"
		}
		enumDefault := field.Desc.Kind() == protoreflect.EnumKind && field.Desc.HasPresence()
		assumptions := ""
		if enumDefault {
			assumptions = " [" + qualified + ".SchemaDefaults native]"
		}
		fmt.Fprintf(w, "theorem %s.schemaSelect%d (native : %s.Primitives.Native)%s (value : %s) :\n", qualified, field.Desc.Number(), sourceNS, assumptions, base)
		fmt.Fprintf(w, "    %s.select native (%s.schemaValue value) %s false = .ok (%s.reflect %s) := by\n", sourceNS, qualified, schemaString(name), sourceNS, view)
		fmt.Fprintf(w, "  rw [%s.schemaValue]\n", qualified)
		if enumDefault {
			fmt.Fprintf(w, "  cases %s with\n  | none => simp [%s.select, %s.Value.field?, List.find?, %s.reflect, %s.Reflect.reflect, %s.SchemaDefaults.enum%d (native := native)]\n  | some item =>\n", access, sourceNS, sourceNS, sourceNS, sourceNS, qualified, field.Desc.Number())
			if group := field.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
				w.WriteString("    cases item\n")
			}
			fmt.Fprintf(w, "    all_goals simp [%s.select, %s.Value.field?, List.find?, %s.reflect, %s.Reflect.reflect, %s.SchemaDefaults.enum%d (native := native)]\n\n", sourceNS, sourceNS, sourceNS, sourceNS, qualified, field.Desc.Number())
			continue
		}
		if group := field.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
			fmt.Fprintf(w, "  cases %s with\n  | none => rfl\n  | some item => cases item <;> rfl\n\n", access)
			continue
		} else if field.Desc.HasPresence() {
			fmt.Fprintf(w, "  cases %s\n", access)
		}
		fmt.Fprintf(w, "  all_goals simp [%s.select, %s.Value.field?, List.find?, %s.reflect, %s.Reflect.reflect, List.attach_map_val]\n\n", sourceNS, sourceNS, sourceNS, sourceNS)
	}
}

func schemaCELEnvironment() string {
	return "(" + sourceNS + ".Environment.forValue native (" + sourceNS + ".reflect value))"
}

func schemaObservationCases(message *protogen.Message, expression string) (options, oneofs, oneofTypes []string) {
	if message == nil {
		return nil, nil, nil
	}
	paths, err := celtolean.SelectPaths(expression)
	if err != nil {
		return nil, nil, nil
	}
	var ordered []string
	for path := range paths {
		ordered = append(ordered, path)
	}
	sort.Strings(ordered)
	seen := map[string]bool{}
	for _, path := range ordered {
		current := message.Desc
		prefix := "value"
		for _, component := range pathComps(path) {
			if strings.HasPrefix(component, "[") {
				break
			}
			field := current.Fields().ByName(protoreflect.Name(component))
			if field == nil || field.IsMap() || field.IsList() {
				break
			}
			storage := prefix + "." + celtolean.LeanIdent(component)
			if group := field.ContainingOneof(); group != nil && !group.IsSynthetic() {
				storage = prefix + "." + celtolean.LeanIdent(string(group.Name()))
				if !seen[storage] {
					oneofs = append(oneofs, storage)
					oneofTypes = append(oneofTypes, baseQualified(current.FullName())+"."+celtolean.LeanIdent(string(group.Name())+"_Type"))
					seen[storage] = true
				}
				prefix = "(match " + storage + " with | some (." + celtolean.LeanIdent(component) + " item) => item | _ => " + descriptorDefaultText(field) + ")"
			} else if field.HasPresence() {
				if !seen[storage] {
					options = append(options, storage)
					seen[storage] = true
				}
				prefix = "(" + storage + ".getD " + descriptorDefaultText(field) + ")"
			} else {
				prefix = storage
			}
			if field.Message() == nil {
				break
			}
			current = field.Message()
		}
	}
	return options, oneofs, oneofTypes
}

func schemaDescriptorRequirements(message *protogen.Message) []string {
	var requirements []string
	seen := map[protoreflect.FullName]bool{}
	var visit func(*protogen.Message)
	visit = func(current *protogen.Message) {
		if current == nil || seen[current.Desc.FullName()] || strings.HasPrefix(string(current.Desc.FullName()), "google.protobuf.") {
			return
		}
		seen[current.Desc.FullName()] = true
		requirements = append(requirements, validQualified(current)+".SchemaDefaults native")
		for _, field := range current.Fields {
			visit(fieldMessage(field))
		}
	}
	visit(message)
	return requirements
}

type schemaCELCertificate struct {
	*celtolean.CertificateDescription
	name      string
	valueType string
	observed  string
}

func schemaCELCertificates(field *protogen.Field, rules *validatepb.FieldRules) ([]schemaCELCertificate, error) {
	return schemaCELContentsCertificates(field, rules, false, "")
}

func schemaCELContentsCertificates(field *protogen.Field, rules *validatepb.FieldRules, item bool, suffix string) ([]schemaCELCertificate, error) {
	if rules.GetIgnore() == validatepb.Ignore_IGNORE_ALWAYS {
		return nil, nil
	}
	var certificates []schemaCELCertificate
	for index, rule := range withBareExpressions(rules.GetCel(), rules.GetCelExpression()) {
		attrs, err := pathAttrsForField(field.Desc, rule.GetExpression())
		if item {
			attrs, err = pathAttrsForElement(field.Desc), nil
		}
		if err != nil {
			return nil, err
		}
		options, oneofs, oneofTypes := schemaObservationCases(fieldMessage(field), rule.GetExpression())
		checked, err := celtolean.Certify(rule.GetExpression(), celtolean.Options{Var: "value", PathAttrs: attrs}, celtolean.CertificateOptions{
			Native: "native", Environment: schemaCELEnvironment(), ObservationSimp: schemaObservationNames(fieldMessage(field)), ObservationCases: options, ObservationOneofs: oneofs, ObservationOneofTypes: oneofTypes,
		})
		if err != nil {
			return nil, fmt.Errorf("field %s CEL %s certificate: %w", field.Desc.FullName(), rule.GetId(), err)
		}
		checked.Requirements = append(checked.Requirements, schemaDescriptorRequirements(fieldMessage(field))...)
		valueType := ""
		if item {
			valueType, err = scalarText(field.Desc.Kind(), enumDesc(field), msgDesc(field))
			if err != nil {
				return nil, err
			}
		}
		certificates = append(certificates, schemaCELCertificate{checked, fmt.Sprintf("%s_%d", suffix, index), valueType, schemaScalar(field, "value")})
	}
	if field.Desc.IsMap() && !item {
		for index, name := range []string{"keys", "values"} {
			inner := rules.GetMap().GetKeys()
			if index == 1 {
				inner = rules.GetMap().GetValues()
			}
			children, err := schemaCELContentsCertificates(field.Message.Fields[index], inner, true, "_"+name)
			if err != nil {
				return nil, err
			}
			certificates = append(certificates, children...)
		}
	} else if field.Desc.IsList() && !item {
		children, err := schemaCELContentsCertificates(field, rules.GetRepeated().GetItems(), true, "_item")
		if err != nil {
			return nil, err
		}
		certificates = append(certificates, children...)
	}
	return certificates, nil
}

func schemaCertificateRequirements(certificates []schemaCELCertificate) []string {
	seen := map[string]bool{}
	var requirements []string
	for _, certificate := range certificates {
		for _, requirement := range certificate.Requirements {
			if !seen[requirement] {
				seen[requirement] = true
				requirements = append(requirements, requirement)
			}
		}
	}
	return requirements
}

func schemaMessageOptions(message *protogen.Message, expression, root string) (celtolean.Options, error) {
	attrs, err := pathAttrsForMessage(message.Desc, expression)
	if err != nil {
		return celtolean.Options{}, err
	}
	views := map[string]celtolean.ThisField{}
	for _, field := range message.Fields {
		name := string(field.Desc.Name())
		view, found, err := descriptorCELPathView(message.Desc, root, name)
		if err != nil {
			return celtolean.Options{}, err
		}
		if found {
			views[name] = view
		} else {
			access := root + "." + celtolean.LeanIdent(name)
			views[name] = celtolean.ThisField{Text: access, Has: descriptorHasText(field.Desc, access)}
		}
	}
	paths, err := descriptorCELPathFields(message.Desc, expression, root, views)
	if err != nil {
		return celtolean.Options{}, err
	}
	return celtolean.Options{Var: root, ThisFields: views, PathAttrs: attrs, PathFields: paths}, nil
}

func schemaMessageCELCertificates(message *protogen.Message) ([]schemaCELCertificate, error) {
	opts, _ := message.Desc.Options().(*descriptorpb.MessageOptions)
	rules, _ := proto.GetExtension(opts, validatepb.E_Message).(*validatepb.MessageRules)
	var certificates []schemaCELCertificate
	for index, rule := range withBareExpressions(rules.GetCel(), rules.GetCelExpression()) {
		attrs, err := pathAttrsForMessage(message.Desc, rule.GetExpression())
		if err != nil {
			return nil, err
		}
		views := map[string]celtolean.ThisField{}
		for _, field := range message.Fields {
			name := string(field.Desc.Name())
			view, found, err := descriptorCELPathView(message.Desc, "value", name)
			if err != nil {
				return nil, err
			}
			if found {
				views[name] = view
			} else {
				access := "value." + celtolean.LeanIdent(name)
				views[name] = celtolean.ThisField{Text: access, Has: descriptorHasText(field.Desc, access)}
			}
		}
		options, oneofs, oneofTypes := schemaObservationCases(message, rule.GetExpression())
		paths, err := descriptorCELPathFields(message.Desc, rule.GetExpression(), "value", views)
		if err != nil {
			return nil, err
		}
		checked, err := celtolean.Certify(rule.GetExpression(), celtolean.Options{Var: "value", ThisFields: views, PathAttrs: attrs, PathFields: paths}, celtolean.CertificateOptions{
			Native: "native", Environment: schemaCELEnvironment(), ObservationSimp: schemaObservationNames(message), ObservationCases: options, ObservationOneofs: oneofs, ObservationOneofTypes: oneofTypes,
		})
		if err != nil {
			return nil, fmt.Errorf("message %s CEL %s certificate: %w", message.Desc.FullName(), rule.GetId(), err)
		}
		checked.Requirements = append(checked.Requirements, schemaDescriptorRequirements(message)...)
		certificates = append(certificates, schemaCELCertificate{checked, fmt.Sprintf("_%d", index), baseQualified(message.Desc.FullName()), validQualified(message) + ".schemaValue value"})
	}
	return certificates, nil
}

func emitSchemaCELMessages(w *strings.Builder, message *protogen.Message) error {
	certificates, err := schemaMessageCELCertificates(message)
	if err != nil {
		return err
	}
	for _, checked := range certificates {
		var requirements strings.Builder
		for _, requirement := range checked.Requirements {
			fmt.Fprintf(&requirements, " [%s]", requirement)
		}
		fmt.Fprintf(w, "theorem %s.schemaCelMessage%s_preserves (native : %s.Primitives.Native)%s (value : %s) :\n", validQualified(message), checked.name, sourceNS, requirements.String(), checked.valueType)
		fmt.Fprintf(w, "    (%s) ↔ %s.accepts (%s.eval native %d %s %s) := %s\n\n", checked.Predicate, sourceNS, sourceNS, checked.Source.Depth, schemaCELEnvironment(), checked.Source.Expr, checked.Proof)
	}
	return nil
}

func emitSchemaReconstruction(w *strings.Builder, message *protogen.Message, fields []*fieldPlan, oneofs []*oneofPlan) {
	qualified := validQualified(message)
	var required, evidence []string
	for _, oneof := range oneofs {
		if oneof.required {
			required = append(required, "value."+oneof.leanName+".isSome = true")
			evidence = append(evidence, "valid."+oneof.presenceConj)
		}
	}
	required = append(required, "True")
	evidence = append(evidence, "True.intro")
	fmt.Fprintf(w, "@[expose] meta def %s.schemaRequiredPresence (value : %s) : Prop :=\n  %s\n\n", qualified, baseQualified(message.Desc.FullName()), strings.Join(required, " ∧ "))
	fmt.Fprintf(w, "theorem %s.schema_required_presence (value : %s) (valid : %s.ValidPred value) :\n    %s.schemaRequiredPresence value := ", qualified, baseQualified(message.Desc.FullName()), qualified, qualified)
	if len(evidence) == 1 {
		w.WriteString("True.intro\n\n")
	} else {
		fmt.Fprintf(w, "⟨%s⟩\n\n", strings.Join(evidence, ", "))
	}
	fmt.Fprintf(w, "theorem %s.schema_observe_ofPred (value : %s) (valid : %s.ValidPred value) :\n", qualified, baseQualified(message.Desc.FullName()), qualified)
	fmt.Fprintf(w, "    %s.schemaValue ((%s.ofPred value valid).toBase) = %s.schemaValue value := by\n", qualified, qualified, qualified)
	for index, oneof := range oneofs {
		fmt.Fprintf(w, "  all_goals cases case%d : value.%s\n  all_goals try (case' some selected => have typed : %s := selected; clear typed; cases selected)\n", index, oneof.leanName, oneof.baseSum)
		if oneof.required {
			fmt.Fprintf(w, "  all_goals try (have present := valid.%s; simp only [case%d, Option.isSome_none, Bool.false_eq_true] at present)\n", oneof.presenceConj, index)
		}
	}
	lemmas := []string{qualified + ".ofPred", qualified + ".toBase", schemaNS + ".subtypeOption_value", schemaNS + ".subtypeRequired_value", schemaNS + ".getSome_value"}
	for index, oneof := range oneofs {
		lemmas = append(lemmas, fmt.Sprintf("case%d", index))
		if oneof.constrained {
			lemmas = append(lemmas, oneof.validSum+".ofPred", oneof.validSum+".toBase")
		}
	}
	fmt.Fprintf(w, "  all_goals simp only [%s]\n", strings.Join(lemmas, ", "))
	var optionCases []string
	for _, field := range fields {
		if field.nested == nil || field.shape != shapeOption {
			continue
		}
		name := fmt.Sprintf("selected%d", field.f.Desc.Number())
		optionCases = append(optionCases, name)
		fmt.Fprintf(w, "  all_goals rcases Option.eq_none_or_eq_some value.%s with %s | ⟨selectedValue, %s⟩\n", field.leanName, name, name)
		if field.required {
			fmt.Fprintf(w, "  all_goals try (solve | have present := valid.%s; simp only [%s, Option.isSome_none, Bool.false_eq_true] at present)\n", field.presenceConj, name)
			fmt.Fprintf(w, "  all_goals try simp only [%s.mapRequired_selected (selected := %s)]\n", schemaNS, name)
		} else {
			fmt.Fprintf(w, "  all_goals try simp only [%s.mapOption_selected (selected := %s)]\n  all_goals try simp only [%s.mapOption_absent (absent := %s)]\n", schemaNS, name, schemaNS, name)
		}
	}
	fmt.Fprintf(w, "  all_goals rw [%s.schemaValue, %s.schemaValue]\n", qualified, qualified)
	lemmas = []string{schemaNS + ".subtypeOption_value", schemaNS + ".subtypeRequired_value", schemaNS + ".getSome_value", "Option.isSome_map", schemaNS + ".mapOption_presence", "Protovalidate.size_mapArray", "Array.isEmpty", "Array.size_map"}
	lemmas = append(lemmas, optionCases...)
	for _, field := range fields {
		if field.nested != nil {
			child := validQualified(field.nested.msg)
			lemmas = append(lemmas, child+".schema_observe_ofPred")
			for _, lemma := range []string{"mapOption_contents", "mapRequired_contents"} {
				lemmas = append(lemmas, schemaNS+"."+lemma+" (make := "+child+".ofPred) (forget := "+child+".toBase) (observe := "+child+".schemaValue) (preserves := "+child+".schema_observe_ofPred)")
			}
			lemmas = append(lemmas, schemaNS+".mapArray_observe_list (make := "+child+".ofPred) (observe := fun item => "+child+".schemaValue item.toBase) (original := "+child+".schemaValue) (preserves := "+child+".schema_observe_ofPred)")
		}
	}
	// A oneof member's payload observation can survive simplification as the
	// child's own preservation statement; close it with that theorem directly.
	var memberObservations []string
	for _, oneof := range oneofs {
		if oneof.constrained {
			lemmas = append(lemmas, oneof.validSum+".ofPred", oneof.validSum+".toBase")
		}
		for _, member := range oneof.members {
			if member.nested != nil {
				child := validQualified(member.nested.msg) + ".schema_observe_ofPred"
				lemmas = append(lemmas, child)
				if !slices.Contains(memberObservations, child) {
					memberObservations = append(memberObservations, child)
				}
			}
		}
	}
	lemmas = append(lemmas, "Option.map_map", "Array.map_map", "List.map_map", "Function.comp_def")
	fmt.Fprintf(w, "  all_goals simp_all [%s]\n", strings.Join(lemmas, ", "))
	fmt.Fprintf(w, "  all_goals simp_all [Protovalidate.mapOption, Protovalidate.mapRequired, Protovalidate.getSome, Protovalidate.subtypeOption, Protovalidate.subtypeRequired, %s]\n\n", strings.Join(lemmas, ", "))
	closers := "assumption | apply And.intro"
	for _, observation := range memberObservations {
		closers += " | exact " + observation + " _ _"
	}
	fmt.Fprintf(w, "  all_goals repeat' first | %s\n\n", closers)
	fmt.Fprintf(w, "noncomputable instance %s.schemaValidatedReflect : %s.Reflect %s :=\n  ⟨fun value => %s.schemaValue value.toBase⟩\n\n", qualified, sourceNS, qualified, qualified)
}

func (fg *fileGen) emitSchemaCELFields(w *strings.Builder, message *protogen.Message, fields []*fieldPlan) error {
	for _, field := range fields {
		opts, _ := field.f.Desc.Options().(*descriptorpb.FieldOptions)
		rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
		if rules.GetIgnore() == validatepb.Ignore_IGNORE_ALWAYS {
			continue
		}
		certificates, err := schemaCELCertificates(field.f, rules)
		if err != nil {
			return err
		}
		for _, checked := range certificates {
			var requirements strings.Builder
			for _, requirement := range checked.Requirements {
				fmt.Fprintf(&requirements, " [%s]", requirement)
			}
			valueType := checked.valueType
			if valueType == "" {
				valueType = field.thisType
				if field.nested != nil && field.shape == shapeList {
					valueType = "Array " + baseQualified(field.nested.msg.Desc.FullName())
				}
			}
			fmt.Fprintf(w, "theorem %s.schemaCel%d%s_preserves (native : %s.Primitives.Native)%s (value : %s) :\n", validQualified(message), field.f.Desc.Number(), checked.name, sourceNS, requirements.String(), valueType)
			fmt.Fprintf(w, "    (%s) ↔ %s.accepts (%s.eval native %d %s %s) := %s\n\n", checked.Predicate, sourceNS, sourceNS, checked.Source.Depth, schemaCELEnvironment(), checked.Source.Expr, checked.Proof)
			if checked.valueType == "" && field.nested != nil && field.shape == shapeList && field.constrained() {
				fmt.Fprintf(w, "theorem %s.schemaCel%d%s_validated_preserves (native : %s.Primitives.Native)%s (value : %s) :\n", validQualified(message), field.f.Desc.Number(), checked.name, sourceNS, requirements.String(), field.thisType)
				fmt.Fprintf(w, "    (%s) ↔ %s.accepts (%s.eval native %d %s %s) := %s\n\n", checked.Predicate, sourceNS, sourceNS, checked.Source.Depth, schemaCELEnvironment(), checked.Source.Expr, checked.Proof)
			}
		}
	}
	return nil
}

func (fg *fileGen) emitSchemaArrayLocals(w *strings.Builder, message *protogen.Message, fields []*fieldPlan) error {
	for _, field := range fields {
		if field.nested == nil || field.shape != shapeList || !field.constrained() {
			continue
		}
		qualified, child := validQualified(message), validQualified(field.nested.msg)
		opts, _ := field.f.Desc.Options().(*descriptorpb.FieldOptions)
		rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
		certificates, err := schemaCELCertificates(field.f, rules)
		if err != nil {
			return err
		}
		var requirements strings.Builder
		for _, requirement := range schemaCertificateRequirements(certificates) {
			fmt.Fprintf(&requirements, " [%s]", requirement)
		}
		mapped := "(Protovalidate.mapArray value " + child + ".ofPred valid)"
		left, err := fg.renderProps(field, mapped)
		if err != nil {
			return err
		}
		right, err := fg.renderProps(field, "value")
		if err != nil {
			return err
		}
		fmt.Fprintf(w, "theorem %s.schemaField%d_local_preserves (native : %s.Primitives.Native)%s (value : Array %s)\n", qualified, field.f.Desc.Number(), sourceNS, requirements.String(), baseQualified(field.nested.msg.Desc.FullName()))
		fmt.Fprintf(w, "    (valid : ∀ item ∈ value, %s.ValidPred item) : (%s) ↔ (%s) := by\n", child, left, right)
		fmt.Fprintf(w, "  have observed : %s.reflect %s = %s.reflect value :=\n    %s.mapArray_reflect value %s.ofPred valid %s.schema_observe_ofPred\n", sourceNS, mapped, sourceNS, schemaNS, child, child)
		var same []string
		for index, checked := range certificates {
			if checked.valueType != "" {
				continue
			}
			fmt.Fprintf(w, "  have mapped%d := %s.schemaCel%d%s_validated_preserves native %s\n", index, qualified, field.f.Desc.Number(), checked.name, mapped)
			fmt.Fprintf(w, "  have original%d := %s.schemaCel%d%s_preserves native value\n", index, qualified, field.f.Desc.Number(), checked.name)
			fmt.Fprintf(w, "  rw [observed] at mapped%d\n  have same%d := mapped%d.trans original%d.symm\n  clear mapped%d original%d\n", index, index, index, index, index, index)
			same = append(same, fmt.Sprintf("same%d", index))
		}
		lemmas := append(same, "Protovalidate.size_mapArray", "Array.isEmpty_iff_size_eq_zero")
		fmt.Fprintf(w, "  simp [%s]\n\n", strings.Join(lemmas, ", "))
	}
	return nil
}

func (fg *fileGen) emitSchemaMessageLocals(w *strings.Builder, message *protogen.Message, fields []*fieldPlan, oneofs []*oneofPlan, props []*propPlan, proofTypes map[string]string, baseVar string) ([]int, error) {
	certificates, err := schemaMessageCELCertificates(message)
	if err != nil {
		return nil, err
	}
	qualified := validQualified(message)
	var emitted []int
	for index, prop := range props[:len(certificates)] {
		paths, err := celtolean.SelectPaths(prop.rule.GetExpression())
		if err != nil {
			return nil, err
		}
		used := map[string]bool{}
		for path := range paths {
			parts := pathComps(path)
			if len(parts) > 0 {
				used[parts[0]] = true
			}
		}
		changed := false
		for _, field := range fields {
			changed = changed || (used[field.protoName] && field.nested != nil)
		}
		if !changed {
			continue
		}
		emitted = append(emitted, index)
		var parameters []string
		presenceParameters := map[string]bool{}
		for _, field := range fields {
			if !used[field.protoName] {
				continue
			}
			if field.shape == shapeOption {
				if field.presenceConj != "" {
					parameters = append(parameters, field.presenceConj)
					presenceParameters[field.presenceConj] = true
				}
				if field.mainConj != "" {
					parameters = append(parameters, field.mainConj)
				}
			} else if field.nested != nil && field.shape == shapeList {
				name := field.elemsConj
				if name == "" {
					name = field.mainConj
				}
				parameters = append(parameters, name)
			}
		}
		for _, oneof := range oneofs {
			needed := false
			for _, member := range oneof.members {
				needed = needed || used[member.plan.protoName]
			}
			if needed {
				if oneof.presenceConj != "" {
					parameters = append(parameters, oneof.presenceConj)
					presenceParameters[oneof.presenceConj] = true
				}
				if oneof.mainConj != "" {
					parameters = append(parameters, oneof.mainConj)
				}
			}
		}
		fmt.Fprintf(w, "theorem %s.schemaMessage%d_local_preserves (%s : %s)", qualified, index, baseVar, baseQualified(message.Desc.FullName()))
		prop.schemaLocalParams = parameters
		for _, name := range parameters {
			fmt.Fprintf(w, " (%s : %s)", name, proofTypes[name])
		}
		fmt.Fprintf(w, " :\n    (%s) ↔ (%s) := by\n  classical\n  try dsimp only\n", prop.predText, prop.canonicalText)
		for _, field := range fields {
			if used[field.protoName] && field.nested != nil && field.shape == shapeOption && field.mainConj != "" {
				child := validQualified(field.nested.msg)
				fmt.Fprintf(w, "  have present%d : ∀ item, %s.%s = some item → %s.schemaRequiredPresence item :=\n    fun item selected => %s.schema_required_presence item (%s item selected)\n", field.f.Desc.Number(), baseVar, field.leanName, child, child, field.mainConj)
			}
		}
		options, groups, groupTypes := schemaObservationCases(message, prop.rule.GetExpression())
		var lemmas []string
		for number, option := range options {
			option = strings.Replace(option, "value", baseVar, 1)
			fmt.Fprintf(w, "  all_goals generalize option%d : %s = selectedOption at *\n  all_goals cases selectedOption\n", number, option)
			lemmas = append(lemmas, fmt.Sprintf("option%d", number))
		}
		for number, group := range groups {
			group = strings.Replace(group, "value", baseVar, 1)
			fmt.Fprintf(w, "  all_goals generalize group%d : %s = selectedGroup at *\n  all_goals cases selectedGroup\n  all_goals try (case' some selected => have typed : %s := selected; clear typed; cases selected)\n", number, group, groupTypes[number])
			lemmas = append(lemmas, fmt.Sprintf("group%d", number))
		}
		for _, name := range parameters {
			if presenceParameters[name] {
				fmt.Fprintf(w, "  all_goals try (solve | simp only [Option.isSome_none, Bool.false_eq_true] at %s)\n", name)
			}
		}
		for _, field := range fields {
			if field.viewName != "" {
				lemmas = append(lemmas, qualified+"."+field.viewName)
			}
		}
		seen := map[protoreflect.FullName]bool{}
		var visit func(*protogen.Message)
		visit = func(current *protogen.Message) {
			if current == nil || seen[current.Desc.FullName()] {
				return
			}
			seen[current.Desc.FullName()] = true
			if info := fg.msgs[current.Desc.FullName()]; info != nil && info.needsValid {
				lemmas = append(lemmas, validQualified(current)+".ofPred", validQualified(current)+".toBase", validQualified(current)+".schemaRequiredPresence")
				for _, oneof := range current.Oneofs {
					if oneof.Desc.IsSynthetic() {
						continue
					}
					constrained := false
					for _, member := range oneof.Fields {
						constrained = constrained || len(info.fieldRules[string(member.Desc.Name())].rules) > 0
						if child := validFieldEdge(info, member, fg.msgs, fg.covered); child != nil && child.needsValid {
							constrained = true
						}
					}
					if constrained {
						home := validQualified(current) + "." + celtolean.LeanIdent(string(oneof.Desc.Name())+"_Type")
						lemmas = append(lemmas, home+".ofPred", home+".toBase", home+".ValidPred")
					}
				}
			}
			for _, field := range current.Fields {
				visit(fieldMessage(field))
			}
		}
		for _, field := range fields {
			visit(fieldMessage(field.f))
		}
		for _, oneof := range oneofs {
			home := oneof.baseSum
			if oneof.constrained {
				home = oneof.validSum
				lemmas = append(lemmas, home+".ValidPred", home+".ofPred", home+".toBase")
			}
			for _, member := range oneof.members {
				lemmas = append(lemmas, home+"."+member.accName)
			}
		}
		lemmas = append(lemmas, "Protovalidate.mapOption", "Protovalidate.mapArray", "Protovalidate.getSome", "Protovalidate.subtypeOption", "Protovalidate.subtypeRequired", "Array.map_map", "Array.getElem?_map", "Array.getElem?_attach", "Array.getElem_attach", "Function.comp_def")
		for pass := 0; pass < 2; pass++ {
			fmt.Fprintf(w, "  all_goals try simp_all [%s]\n", strings.Join(lemmas, ", "))
			for number := range groups {
				fmt.Fprintf(w, "  all_goals try simp only [%s.mapRequired_selected (selected := group%d)]\n", schemaNS, number)
			}
		}
		fmt.Fprintf(w, "  all_goals simp_all [Protovalidate.mapRequired, %s]\n\n", strings.Join(lemmas, ", "))
	}
	return emitted, nil
}

func (fg *fileGen) emitSchemaNativePreservation(w *strings.Builder, message *protogen.Message, fields []*fieldPlan, oneofs []*oneofPlan, props []*propPlan, proofTypes map[string]string, order []string, baseVar string, localMessages []int) error {
	qualified := validQualified(message)
	canonical := map[string]string{}
	arrayFields := map[string]*fieldPlan{}
	for name, statement := range proofTypes {
		canonical[name] = statement
	}
	for _, field := range fields {
		if field.nested != nil && field.shape == shapeList && field.constrained() {
			statement, err := fg.renderProps(field, baseVar+"."+field.leanName)
			if err != nil {
				return err
			}
			canonical[field.mainConj] = statement
			arrayFields[field.mainConj] = field
		}
	}
	propIndex := map[string]int{}
	for index, prop := range props {
		canonical[prop.name] = prop.canonicalText
		propIndex[prop.name] = index
	}
	var statements []string
	for _, name := range order {
		statements = append(statements, "("+canonical[name]+")")
	}
	statements = append(statements, "True")
	fmt.Fprintf(w, "@[expose] meta def %s.schemaPred (%s : %s) : Prop :=\n  %s\n\n", qualified, baseVar, baseQualified(message.Desc.FullName()), strings.Join(statements, " ∧ "))
	requirements, err := fg.schemaMessageRequirements(message)
	if err != nil {
		return err
	}
	var assumptions string
	for _, requirement := range requirements {
		if !strings.Contains(assumptions, "["+requirement+"]") && !strings.Contains(assumptions, "[_root_."+requirement+"]") {
			assumptions += " [" + requirement + "]"
		}
	}
	fmt.Fprintf(w, "theorem %s.schema_native_preserves (native : %s.Primitives.Native)%s (%s : %s) :\n    %s.ValidPred %s ↔ %s.schemaPred %s := by\n  classical\n", qualified, sourceNS, assumptions, baseVar, baseQualified(message.Desc.FullName()), qualified, baseVar, qualified, baseVar)
	unfold := []string{"Protovalidate.mapOption", "Protovalidate.mapRequired", "Protovalidate.getSome", "Protovalidate.subtypeOption", "Protovalidate.subtypeRequired"}
	for index, oneof := range oneofs {
		fmt.Fprintf(w, "  all_goals cases case%d : %s.%s\n  all_goals try (case' some selected => have typed : %s := selected; clear typed; cases selected)\n", index, baseVar, oneof.leanName, oneof.baseSum)
		unfold = append(unfold, fmt.Sprintf("case%d", index))
		home := oneof.baseSum
		if oneof.constrained {
			home = oneof.validSum
			unfold = append(unfold, home+".ofPred", home+".toBase", home+".ValidPred")
		}
		for _, member := range oneof.members {
			unfold = append(unfold, home+"."+member.accName)
		}
	}
	for _, field := range fields {
		if field.viewName != "" {
			unfold = append(unfold, qualified+"."+field.viewName)
		}
	}
	locals := map[int]bool{}
	for _, index := range localMessages {
		locals[index] = true
	}
	w.WriteString("  all_goals\n    constructor\n")
	for direction := 0; direction < 2; direction++ {
		forward := direction == 0
		w.WriteString("    · intro valid\n")
		refs := map[string]string{}
		var binders []string
		for index, name := range order {
			if forward {
				refs[name] = "valid." + name
			} else {
				refs[name] = fmt.Sprintf("checked%d", index)
				binders = append(binders, refs[name])
			}
		}
		if !forward && len(order) > 0 {
			fmt.Fprintf(w, "      rcases valid with ⟨%s, _⟩\n", strings.Join(binders, ", "))
		}
		for index, oneof := range oneofs {
			if oneof.required {
				fmt.Fprintf(w, "      all_goals try (solve | have present := %s; simp only [case%d, Option.isSome_none, Bool.false_eq_true] at present)\n", refs[oneof.presenceConj], index)
			}
		}
		var proofs []string
		for _, name := range order {
			proof := refs[name]
			mode := "mp"
			if !forward {
				mode = "mpr"
			}
			if field := arrayFields[name]; field != nil {
				proof = fmt.Sprintf("(%s.schemaField%d_local_preserves native %s.%s %s).%s %s", qualified, field.f.Desc.Number(), baseVar, field.leanName, refs[field.elemsConj], mode, proof)
			} else if index, ok := propIndex[name]; ok {
				if locals[index] {
					var args []string
					for _, parameter := range props[index].schemaLocalParams {
						args = append(args, refs[parameter])
					}
					proof = fmt.Sprintf("(%s.schemaMessage%d_local_preserves %s %s).%s %s", qualified, index, baseVar, strings.Join(args, " "), mode, proof)
				} else {
					// simp leaves decidability instances phrased over the original
					// oneof accessor, so the closing step falls back to `exact`,
					// which identifies them by unfolding.
					proof = "(by have result := " + proof + "; "
					for index, oneof := range oneofs {
						if oneof.required && oneof.constrained {
							proof += fmt.Sprintf("(try simp only [%s.mapRequired_selected (selected := case%d)] at result ⊢); ", schemaNS, index)
						} else if oneof.constrained {
							proof += fmt.Sprintf("(try simp only [%s.mapOption_selected (selected := case%d)] at result ⊢); (try simp only [%s.mapOption_absent (absent := case%d)] at result ⊢); ", schemaNS, index, schemaNS, index)
						}
					}
					proof += "(try simp only [" + strings.Join(unfold, ", ") + "] at result ⊢); first | simpa only [" + strings.Join(unfold, ", ") + "] using result | exact result)"
				}
			}
			if forward {
				proofs = append(proofs, proof)
			} else {
				proofs = append(proofs, name+" := "+proof)
			}
		}
		if forward {
			proofs = append(proofs, "True.intro")
			if len(proofs) == 1 {
				w.WriteString("      all_goals exact True.intro\n")
			} else {
				fmt.Fprintf(w, "      all_goals exact ⟨%s⟩\n", strings.Join(proofs, ", "))
			}
		} else {
			fmt.Fprintf(w, "      all_goals exact { %s }\n", strings.Join(proofs, ", "))
		}
	}
	w.WriteString("\n")
	return nil
}

func (fg *fileGen) emitScalarSchemaPreservation(w *strings.Builder, message *protogen.Message, fields []*fieldPlan, oneofs []*oneofPlan, localMessages []int) error {
	if !fg.schemaScalarProofMessage(message) {
		return fmt.Errorf("message %s is outside the certified schema fragment", message.Desc.FullName())
	}
	messageCertificates, err := schemaMessageCELCertificates(message)
	if err != nil {
		return err
	}
	requirements, err := fg.schemaMessageRequirements(message)
	if err != nil {
		return err
	}
	qualified := validQualified(message)
	base := baseQualified(message.Desc.FullName())
	assumptions, arguments := "", ""
	if schemaMessageRecognizers(message) {
		assumptions = " (recognized : " + sourceNS + ".Primitives.Recognizers native)"
		arguments = " recognized"
	}
	for _, requirement := range requirements {
		if !strings.Contains(assumptions, "["+requirement+"]") && !strings.Contains(assumptions, "[_root_."+requirement+"]") {
			assumptions += " [" + requirement + "]"
		}
	}
	fmt.Fprintf(w, "theorem %s.schema_preserves (native : %s.Primitives.Native)%s (b : %s) :\n", qualified, sourceNS, assumptions, base)
	fmt.Fprintf(w, "    %s.ValidPred b ↔ %s.schemaRules.Accepts native (%s.schemaValue b) := by\n", qualified, qualified, qualified)
	w.WriteString("  classical\n")
	fmt.Fprintf(w, "  rw [%s.schema_native_preserves native b]\n", qualified)
	var certified, hypotheses, descriptors []string
	for _, field := range message.Fields {
		opts, _ := field.Desc.Options().(*descriptorpb.FieldOptions)
		rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
		args := ""
		if schemaRecognizerRules(rules) || (schemaNestedIncluded(field, rules) && schemaMessageRecognizers(fieldMessage(field))) {
			args = " recognized"
		}
		proof := fmt.Sprintf("field%d", field.Desc.Number())
		value := " b." + celtolean.LeanIdent(string(field.Desc.Name()))
		if group := field.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
			value = ""
		}
		fmt.Fprintf(w, "  have %s := %s.schemaField%d_preserves native%s%s\n", proof, qualified, field.Desc.Number(), args, value)
		certified = append(certified, "← "+proof)
		hypotheses = append(hypotheses, proof)
		descriptors = append(descriptors, fmt.Sprintf("%s.schemaField%d", qualified, field.Desc.Number()))
	}
	unfold := append([]string{qualified + ".schemaRules", qualified + ".schemaValue", schemaNS + ".MessageRules.Accepts", schemaNS + ".Rules.Accepts", sourceNS + ".Value.field?", schemaNS + ".Field.inMessageOneof", "List.find?", "Option.map", "Option.any", "List.pairwise_cons"}, descriptors...)
	fmt.Fprintf(w, "  simp only [%s.schemaRules, %s.schemaValue, %s.MessageRules.Accepts, %s.Rules.accepts_message_object, %s.Rules.accepts_and, %s.Rules.accepts_field, %s.Rules.accepts_pass, %s.Rules.accepts_oneof_iff]\n", qualified, qualified, schemaNS, schemaNS, schemaNS, schemaNS, schemaNS, schemaNS)
	for index, oneof := range oneofs {
		fmt.Fprintf(w, "  all_goals cases case%d : b.%s\n  all_goals try (case' some selected => have typed : %s := selected; clear typed; cases selected)\n", index, oneof.leanName, oneof.baseSum)
		unfold = append(unfold, fmt.Sprintf("case%d", index))
		if oneof.constrained {
			unfold = append(unfold, oneof.sumLocal+".ValidPred")
		}
	}
	if len(oneofs) > 0 {
		unfold = append(unfold, schemaNS+".Field.Accepts")
		w.WriteString("  all_goals\n")
	}
	outer := w
	if len(oneofs) > 0 {
		w = &strings.Builder{}
	}
	fmt.Fprintf(w, "  simp [%s, - true_iff, - iff_true] at %s ⊢\n", strings.Join(unfold, ", "), strings.Join(hypotheses, " "))
	for _, proof := range certified {
		fmt.Fprintf(w, "  try simp only [%s, true_and, and_true]\n", proof)
	}
	fmt.Fprintf(w, "  clear %s\n", strings.Join(hypotheses, " "))
	for _, checked := range messageCertificates {
		fmt.Fprintf(w, "  have messageCel%s := %s.schemaCelMessage%s_preserves native b\n", checked.name, qualified, checked.name)
		fmt.Fprintf(w, "  dsimp only [%s.reflect, %s.Reflect.reflect] at messageCel%s\n", sourceNS, sourceNS, checked.name)
		fmt.Fprintf(w, "  rw [%s.schemaValue] at messageCel%s\n", qualified, checked.name)
		for index := range oneofs {
			fmt.Fprintf(w, "  simp only [case%d] at messageCel%s\n", index, checked.name)
		}
		fmt.Fprintf(w, "  simp [Option.any, Option.map, - true_iff, - iff_true] at messageCel%s\n", checked.name)
		fmt.Fprintf(w, "  try simp only [%s.Annotation.Accepts, ← messageCel%s]\n", schemaNS, checked.name)
		fmt.Fprintf(w, "  clear messageCel%s\n", checked.name)
	}
	finalUnfold := []string{qualified + ".schemaPred", "List.pairwise_cons", "Protovalidate.mapOption", "Protovalidate.getSome", "Protovalidate.subtypeOption", "Protovalidate.subtypeRequired", "Option.any", "and_assoc"}
	for index, oneof := range oneofs {
		finalUnfold = append(finalUnfold, fmt.Sprintf("case%d", index))
		if oneof.constrained {
			finalUnfold = append(finalUnfold, oneof.validSum+".ValidPred", oneof.validSum+".ofPred", oneof.validSum+".toBase")
		}
		for _, member := range oneof.members {
			home := oneof.baseSum
			if oneof.constrained {
				home = oneof.validSum
			}
			finalUnfold = append(finalUnfold, home+"."+member.accName)
		}
	}
	fmt.Fprintf(w, "  all_goals try simp [%s]\n", strings.Join(finalUnfold, ", "))
	w.WriteString("  all_goals try (intros; rfl)\n")
	w.WriteString("  all_goals try (solve | grind only)\n\n")
	if len(oneofs) > 0 {
		for _, line := range strings.Split(strings.TrimSuffix(w.String(), "\n"), "\n") {
			outer.WriteString("  " + line + "\n")
		}
		w = outer
	}
	fmt.Fprintf(w, "theorem %s.validate_source_sound (native : %s.Primitives.Native)%s {b : %s} {v : %s}\n", qualified, sourceNS, assumptions, base, qualified)
	fmt.Fprintf(w, "    (accepted : %s.validate b = .ok v) : %s.schemaRules.Accepts native (%s.schemaValue b) :=\n", qualified, qualified, qualified)
	fmt.Fprintf(w, "  (%s.schema_preserves native%s b).mp (%s.validate_sound accepted)\n\n", qualified, arguments, qualified)
	fmt.Fprintf(w, "theorem %s.validate_source_complete (native : %s.Primitives.Native)%s {b : %s}\n", qualified, sourceNS, assumptions, base)
	fmt.Fprintf(w, "    (accepted : %s.schemaRules.Accepts native (%s.schemaValue b)) : (%s.validate b).isOk :=\n", qualified, qualified, qualified)
	fmt.Fprintf(w, "  %s.validate_complete ((%s.schema_preserves native%s b).mpr accepted)\n\n", qualified, qualified, arguments)
	return nil
}

// emitSchemaObservations retains raw field descriptors, defaults, and the
// exact native base-field observations. Absent message values remain finite
// defaultObject sentinels; no recursive default is eagerly unfolded.
func (fg *fileGen) emitSchemaObservations(w *strings.Builder, file *protogen.File) error {
	observations := &strings.Builder{}
	var messages []*protogen.Message
	seen := map[protoreflect.FullName]bool{}
	var visit func(*protogen.Message)
	visit = func(message *protogen.Message) {
		if seen[message.Desc.FullName()] || message.Desc.IsMapEntry() {
			return
		}
		seen[message.Desc.FullName()] = true
		for _, field := range message.Fields {
			child := fieldMessage(field)
			if child != nil && child.Desc.ParentFile().Path() == file.Desc.Path() {
				visit(child)
			}
		}
		messages = append(messages, message)
	}
	for _, message := range file.Messages {
		walkMessages(message, visit)
	}
	if len(messages) > 0 {
		observations.WriteString("mutual\n")
	}
	for _, message := range messages {
		qualified := validQualified(message)
		for _, field := range message.Fields {
			fmt.Fprintf(w, "@[expose] meta def %s.schemaField%d : %s.Field := %s\n",
				qualified, field.Desc.Number(), schemaNS, schemaField(field))
			opts, _ := field.Desc.Options().(*descriptorpb.FieldOptions)
			rules, _ := proto.GetExtension(opts, validatepb.E_Field).(*validatepb.FieldRules)
			standard, err := schemaStandard(field, rules)
			if err != nil {
				return fmt.Errorf("field %s: %w", field.Desc.FullName(), err)
			}
			fmt.Fprintf(w, "@[expose] meta def %s.schemaStandard%d : Option %s.Standard := %s\n",
				qualified, field.Desc.Number(), schemaNS, standard)
		}
		fmt.Fprintf(w, "@[expose] meta def %s.schemaDefaultField : String → Option (Bool × %s.Value)\n", qualified, sourceNS)
		for _, field := range message.Fields {
			fmt.Fprintf(w, "  | %s => some (false, %s)\n", schemaString(string(field.Desc.Name())), schemaDefault(field.Desc))
		}
		w.WriteString("  | _ => none\n\n")
		fmt.Fprintf(w, "class %s.SchemaDefaults (native : %s.Primitives.Native) : Prop where\n", qualified, sourceNS)
		fmt.Fprintf(w, "  field : ∀ name, native.defaultField %s name = %s.schemaDefaultField name\n", schemaString(string(message.Desc.FullName())), qualified)
		for _, field := range message.Fields {
			if field.Desc.Kind() == protoreflect.EnumKind && !field.Desc.IsList() && !field.Desc.IsMap() {
				fmt.Fprintf(w, "  enum%d : (%s : %s).toInt32 = 0\n", field.Desc.Number(), descriptorDefaultText(field.Desc), baseQualified(field.Enum.Desc.FullName()))
			}
		}
		w.WriteString("\n")
		fmt.Fprintf(observations, "@[expose] meta def %s.schemaValue (value : %s) : %s.Value :=\n",
			qualified, baseQualified(message.Desc.FullName()), sourceNS)
		fmt.Fprintf(observations, "  .object %s [\n", schemaString(string(message.Desc.FullName())))
		for index, field := range message.Fields {
			name := string(field.Desc.Name())
			access := "value." + celtolean.LeanIdent(name)
			present := descriptorHasText(field.Desc, access)
			contents := ""
			if group := field.Desc.ContainingOneof(); group != nil && !group.IsSynthetic() {
				access = "value." + celtolean.LeanIdent(string(group.Name()))
				present = access + ".any (· matches ." + celtolean.LeanIdent(name) + " _)"
				matchAccess := access
				if schemaRecursiveField(field) {
					matchAccess = "h_" + name + " : " + access
				}
				contents = "(match " + matchAccess + " with | some (." + celtolean.LeanIdent(name) + " item) => " + schemaScalar(field, "item") + " | _ => " + schemaDefault(field.Desc) + ")"
			} else if field.Desc.HasPresence() {
				present = access + ".isSome"
				matchAccess := access
				if schemaRecursiveField(field) {
					matchAccess = "h_" + name + " : " + access
				}
				contents = "(match " + matchAccess + " with | some item => " + schemaScalar(field, "item") + " | none => " + schemaDefault(field.Desc) + ")"
			} else {
				contents = schemaContents(field, access)
			}
			comma := ","
			if index == len(message.Fields)-1 {
				comma = ""
			}
			fmt.Fprintf(observations, "    (%s, (%s), %s)%s\n", schemaString(name), present, contents, comma)
		}
		observations.WriteString("  ]\n")
		if schemaRecursive(message) {
			observations.WriteString("termination_by sizeOf value\ndecreasing_by\n  all_goals\n    try have member := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp item.property)\n    try have member := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp entry.property)\n    try have pairBound : sizeOf entry.val.2 < sizeOf entry.val := by cases entry.val; simp; omega\n")
			for _, field := range message.Fields {
				if field.Desc.IsMap() && schemaRecursiveField(field) {
					access := "value." + celtolean.LeanIdent(string(field.Desc.Name()))
					fmt.Fprintf(observations, "    have mapSize%d : sizeOf %s = 1 + sizeOf %s.entries := by cases %s; simp\n", field.Desc.Number(), access, access, access)
				}
			}
			fmt.Fprintf(observations, "    cases value\n    simp_all [%s.mk.sizeOf_spec]\n    omega\n", baseQualified(message.Desc.FullName()))
		}
		observations.WriteString("\n")
	}
	if len(messages) > 0 {
		observations.WriteString("end\n\n")
	}
	w.WriteString(observations.String())
	var enums []*protogen.Enum
	enums = append(enums, file.Enums...)
	for _, message := range messages {
		enums = append(enums, message.Enums...)
	}
	for _, enum := range enums {
		local := string(enum.Desc.FullName())
		if pkg := string(file.Desc.Package()); pkg != "" {
			local = strings.TrimPrefix(local, pkg+".")
		}
		instance := "_root_." + validNamespace(file.Desc.Package()) + "." + qualifyParts(local) + ".schemaReflect"
		fmt.Fprintf(w, "meta instance %s : %s.Reflect %s := ⟨fun value => .signed value.toInt32.toInt⟩\n\n", instance, sourceNS, baseQualified(enum.Desc.FullName()))
	}
	for _, message := range messages {
		fmt.Fprintf(w, "meta instance %s.schemaReflect : %s.Reflect %s := ⟨%s.schemaValue⟩\n\n",
			validQualified(message), sourceNS, baseQualified(message.Desc.FullName()), validQualified(message))
	}
	for _, message := range messages {
		emitSchemaSelectors(w, message)
	}
	for _, message := range messages {
		if err := fg.emitSchemaRules(w, message); err != nil {
			return err
		}
	}
	return nil
}
