package celtolean

import (
	"fmt"
	"math"
	"strconv"
	"strings"

	"github.com/google/cel-go/common/ast"
	"github.com/google/cel-go/common/types"
)

// SourceDescription preserves the original CEL parse tree independently of
// the optimized Lean proposition. Expr is a Cel.Source.Expr constructor term;
// Depth bounds structural evaluation, not collection length or value size.
// The parser/direct serialization is an explicit observation boundary. It
// does not certify lowering: generated Lean certificates perform that check.
type SourceDescription struct {
	Original string `json:"original"`
	Expr     string `json:"expr"`
	Depth    int    `json:"depth"`
}

// DescribeSource observes the original parser tree without invoking any
// optimized translation or consulting Lean field/type renderings.
func DescribeSource(original string) (*SourceDescription, error) {
	root, err := parseCEL(original)
	if err != nil {
		return nil, err
	}
	expression, depth, err := sourceExpr(root)
	if err != nil {
		return nil, err
	}
	return &SourceDescription{Original: original, Expr: expression, Depth: depth}, nil
}

// sourceExpr is deliberately independent of translator.expr: no domain
// lookup, variable renaming, constant folding, operator lowering or guards.
func sourceExpr(e ast.Expr) (string, int, error) {
	child := func(e ast.Expr) (string, int, error) { return sourceExpr(e) }
	children := func(es []ast.Expr) (string, int, error) {
		parts, depth := make([]string, len(es)), 0
		for i, e := range es {
			text, d, err := sourceExpr(e)
			if err != nil {
				return "", 0, err
			}
			parts[i] = text
			depth = max(depth, d)
		}
		return "[" + strings.Join(parts, ", ") + "]", depth, nil
	}
	switch e.Kind() {
	case ast.LiteralKind:
		var literal string
		switch value := e.AsLiteral().(type) {
		case types.Null:
			literal = ".null"
		case types.Bool:
			literal = ".boolean " + strconv.FormatBool(bool(value))
		case types.Int:
			literal = ".signed (" + strconv.FormatInt(int64(value), 10) + ")"
		case types.Uint:
			literal = ".unsigned " + strconv.FormatUint(uint64(value), 10)
		case types.Double:
			literal = fmt.Sprintf(".double 0x%016x", math.Float64bits(float64(value)))
		case types.String:
			literal = ".string " + leanString(string(value))
		case types.Bytes:
			bytes := make([]string, len(value))
			for i, b := range []byte(value) {
				bytes[i] = strconv.FormatUint(uint64(b), 10)
			}
			literal = ".bytes [" + strings.Join(bytes, ", ") + "]"
		default:
			return "", 0, fmt.Errorf("unsupported CEL source literal %T", value)
		}
		return "(.literal (" + literal + "))", 1, nil
	case ast.IdentKind:
		return "(.ident " + leanString(e.AsIdent()) + ")", 1, nil
	case ast.SelectKind:
		sel := e.AsSelect()
		operand, depth, err := child(sel.Operand())
		if err != nil {
			return "", 0, err
		}
		return "(.select " + operand + " " + leanString(sel.FieldName()) + " " + strconv.FormatBool(sel.IsTestOnly()) + ")", depth + 1, nil
	case ast.CallKind:
		call := e.AsCall()
		args, depth, err := children(call.Args())
		if err != nil {
			return "", 0, err
		}
		receiver := "none"
		if call.IsMemberFunction() {
			text, d, err := child(call.Target())
			if err != nil {
				return "", 0, err
			}
			receiver = "(some " + text + ")"
			depth = max(depth, d)
		}
		return "(.call " + leanString(call.FunctionName()) + " " + receiver + " " + args + ")", depth + 1, nil
	case ast.ListKind:
		values, depth, err := children(e.AsList().Elements())
		return "(.list " + values + ")", depth + 1, err
	case ast.MapKind:
		entries := e.AsMap().Entries()
		parts, depth := make([]string, len(entries)), 0
		for i, entry := range entries {
			key, kd, err := child(entry.AsMapEntry().Key())
			if err != nil {
				return "", 0, err
			}
			value, vd, err := child(entry.AsMapEntry().Value())
			if err != nil {
				return "", 0, err
			}
			parts[i] = "(" + key + ", " + value + ")"
			depth = max(depth, max(kd, vd))
		}
		return "(.map [" + strings.Join(parts, ", ") + "])", depth + 1, nil
	default:
		return "", 0, fmt.Errorf("unsupported original CEL source node %v", e.Kind())
	}
}
