// Optional CEL-Go reference for the frozen typed corpus. Keep Lean
// generation out of this program so the two paths cannot agree by construction.
package main

import (
	"fmt"
	"math"
	"net"
	"net/netip"
	"os"
	"strings"

	"github.com/google/cel-go/cel"
	"github.com/google/cel-go/common/types"
	"github.com/google/cel-go/common/types/ref"
)

// These overloads are supplied by Protovalidate, outside the stock CEL
// library. Exercise the same argument evaluation and error propagation with
// the Go operators for the domains represented in this corpus.
func extensions() []cel.EnvOption {
	family := func(a netip.Addr, v ref.Val) bool {
		return v == types.Int(0) || v == types.Int(4) && a.Is4() || v == types.Int(6) && a.Is6()
	}
	prefix := func(x, version, strict ref.Val) ref.Val {
		p, err := netip.ParsePrefix(string(x.(types.String)))
		return types.Bool(err == nil && family(p.Addr(), version) && (strict == types.False || p.Masked() == p))
	}
	return []cel.EnvOption{
		cel.Variable("this", cel.DynType),
		cel.Function("unique", cel.MemberOverload("unique_doubles", []*cel.Type{cel.ListType(cel.DoubleType)}, cel.BoolType,
			cel.UnaryBinding(func(x ref.Val) ref.Val {
				seen := map[float64]bool{}
				for _, v := range x.Value().([]float64) {
					if seen[v] {
						return types.False
					}
					seen[v] = true
				}
				return types.True
			}))),
		cel.Function("isInf", cel.MemberOverload("inf_sign", []*cel.Type{cel.DoubleType, cel.IntType}, cel.BoolType,
			cel.BinaryBinding(func(x, s ref.Val) ref.Val {
				return types.Bool(math.IsInf(float64(x.(types.Double)), int(s.(types.Int))))
			}))),
		cel.Function("isIp", cel.MemberOverload("ip_version", []*cel.Type{cel.StringType, cel.IntType}, cel.BoolType,
			cel.BinaryBinding(func(x, v ref.Val) ref.Val {
				addr, err := netip.ParseAddr(string(x.(types.String)))
				return types.Bool(err == nil && family(addr, v))
			}))),
		cel.Function("isIpPrefix",
			cel.MemberOverload("prefix_strict", []*cel.Type{cel.StringType, cel.BoolType}, cel.BoolType,
				cel.BinaryBinding(func(x, b ref.Val) ref.Val { return prefix(x, types.Int(0), b) })),
			cel.MemberOverload("prefix_version", []*cel.Type{cel.StringType, cel.IntType}, cel.BoolType,
				cel.BinaryBinding(func(x, v ref.Val) ref.Val { return prefix(x, v, types.False) })),
			cel.MemberOverload("prefix_both", []*cel.Type{cel.StringType, cel.IntType, cel.BoolType}, cel.BoolType,
				cel.FunctionBinding(func(args ...ref.Val) ref.Val { return prefix(args[0], args[1], args[2]) }))),
		cel.Function("isHostAndPort", cel.MemberOverload("host_port", []*cel.Type{cel.StringType, cel.BoolType}, cel.BoolType,
			cel.BinaryBinding(func(x, b ref.Val) ref.Val {
				host, port, err := net.SplitHostPort(string(x.(types.String)))
				return types.Bool(err == nil && host != "" && (b == types.False || port != ""))
			}))),
	}
}

func checkCEL(path string) {
	data, err := os.ReadFile(path)
	if err != nil {
		panic(err)
	}
	env, err := cel.NewEnv(extensions()...)
	if err != nil {
		panic(err)
	}
	values := inputs()
	if len(values) != 313 {
		panic("incomplete CEL inputs")
	}
	for _, line := range strings.Split(strings.TrimSuffix(string(data), "\n"), "\n") {
		fields := strings.Split(line, "\t")
		if len(fields) != 5 {
			panic(line)
		}
		name, want, expr := fields[0], fields[3], fields[4]
		input, ok := values[name]
		if !ok {
			panic("missing or duplicate input " + name)
		}
		delete(values, name)
		ast, issues := env.Compile(expr)
		if issues.Err() != nil {
			panic(fmt.Sprintf("%s: %v", name, issues.Err()))
		}
		p, err := env.Program(ast)
		if err != nil {
			panic(err)
		}
		result, _, err := p.Eval(map[string]any{"this": input})
		got := fmt.Sprint(result)
		if types.IsError(result) {
			got = "error"
		} else if err != nil {
			panic(err)
		}
		if got != want {
			panic(fmt.Sprintf("%s: got %s, expected %s", name, got, want))
		}
	}
	if len(values) > 0 {
		panic("missing CEL expectations")
	}
}
