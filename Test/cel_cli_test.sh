#!/usr/bin/env bash
set -euo pipefail

cli=$1
json=$("$cli" -json true)
[[ $json == *'"kind":"bool"'*'"lean":"true"'*'"prec":1024'* ]]
[[ $("$cli" --json 'dyn(false)') == *'"kind":"bool"'*'"lean":"false"'* ]]
for value in 1 t T true True TRUE; do
  test "$("$cli" -json="$value" true)" = "$json"
done
for value in 0 f F false False FALSE; do
  test "$("$cli" -json="$value" true)" = true
done
test "$("$cli" -json --json=0 true)" = true
test "$("$cli" 'this > 0')" = 'x > 0'
[[ $("$cli" -json '(this > 0) == (this < 2)') == *'"kind":"prop"'*'"lean":"x > 0 ↔ x < 2"'*'"prec":20'* ]]
test "$("$cli" '(this > 0) != (this < 2)')" = '¬(x > 0 ↔ x < 2)'
[[ $("$cli" '[1].all(i, i > 0) == [2].exists(j, j > 0)') == *"∀ i ∈"*" ↔ "*"∃ j ∈"* ]]
test "$("$cli" 'this != null')" = 'x ≠ none'
test "$("$cli" 'dyn(null)')" = none
[[ $("$cli" '[].map(i, [null]).size() == 0') == *'Array (Array ('*'NullValue))'* ]]
test "$("$cli" 'this == []')" = 'x = #[]'
test "$("$cli" '{} == this')" = 'Std.HashMap.ofList [] = x'
test "$("$cli" 'this in []')" = False
test "$("$cli" 'this in {}')" = False
# The free subject in an empty body cannot provide a type after lowering.
left='[].filter(i, i == this)'
right='[].filter(j, j == dyn(1u))'
for pair in "$left, $right" "$right, $left"; do
  out=$("$cli" "[$pair].size() == 2")
  [[ $out == *'#[(#[] : Array (UInt64)), (#[] : Array (UInt64))].size'* ]]
done
test "$("$cli" 'has(this.a.b.c)')" = 'x.aD.bD.has_c'
for field in encode decode toMessage fromMessage builder merge decoder_rep decoder_rep_packed; do
  test "$("$cli" "this.$field > 0")" = "x.${field}_ > 0"
  test "$("$cli" "has(this.$field)")" = "x.has_${field}_"
  test "$("$cli" "this.$field.end")" = "x.${field}_D.«end»"
  test "$("$cli" "has(this.$field.decode)")" = "x.${field}_D.has_decode_"
done
test "$("$cli" 'has(this.end)')" = 'x.has_end'
test "$("$cli" 'this.end.encode')" = 'x.endD.encode_'
[[ $("$cli" "{'encode': 1}.encode == 1") == *'["encode"]?'* ]]
test "$("$cli" "'k' in this.labels")" = 'Cel.containsBy (fun a b => a == b) "k" (Cel.toList x.labels)'
test "$(printf 'this == null' | "$cli" --)" = 'x = none'
absolute=$("$cli" -json 'this == .x')
[[ $absolute == *'"lean":"x_1 = x"'*'"var":"x_1"'*'free identifier \".x\" rendered as \"x\"'* ]]
both=$("$cli" -json 'this == .x && this == x')
[[ $both == *'"lean":"(x_1 = x) ∧ (x_1 = x)"'*'"var":"x_1"'* ]]
[[ $both == *'\".x\" rendered as \"x\"'*'\"x\" kept verbatim'* ]]
[[ $("$cli" -json 'this.all(x, x == .x)') == *'"lean":"∀ x_2 ∈ x_1, x_2 = x"'* ]]
test "$("$cli" -var default 'this > 0')" = 'default_1 > 0'
test "$("$cli" -var _root_ 'this > 0')" = '_root__1 > 0'
test "$(printf 'this > 0' | "$cli" -var s)" = 's > 0'
test "$("$cli" -var b.name 'this.startsWith("a")')" = 'b.name.startsWith "a"'
test "$("$cli" 'dyn(this).all(k, k.foo == 1)')" = '∀ k ∈ x, k.foo = 1'
case $("$cli" 'this.all(x, x > 0)') in *"∀ x ∈ x_1, x > 0"*) ;; *) exit 1 ;; esac
case $("$cli" -var b.items 'this.all(b, b > 0)') in *"b.items"*"∀ b_1 ∈"*) ;; *) exit 1 ;; esac
case $("$cli" -json 'this.matches("abc") && cap > 0') in
  *'"kind":"prop"'*'"regexes":["abc"]'*'"source":{"depth":3'*'"warnings":["free identifier'*) ;;
  *) exit 1 ;;
esac
for expr in "matches(this, 'abc')" "this.matches('abc')"; do
  out=$("$cli" "$expr")
  test "$out" = 'Cel.regexMatch x "abc"'
done
for expr in 'size(this) == 3' 'this.size() == 3'; do
  out=$("$cli" "$expr")
  test "$out" = '(if h : x.size < 9223372036854775808 then x.size = 3 else False)'
done
[[ $("$cli" -json "matches(this, 'abc')") == *'"regexes":["abc"]'* ]]
mixed="matches(this, 'z') && this.matches('a') || matches(this, 'm') || this.matches('z')"
[[ $("$cli" -json "$mixed") == *'"regexes":["a","m","z"]'* ]]
out=$(printf 'positive\tInt32\tdom=int32\tthis > 0\n' |
  "$cli" -batch - -namespace Demo -import Test.CelTypes)
[[ $out == *"import Test.CelTypes"*"namespace Demo"*"abbrev positive"*"Decidable"* ]]

batch() {
  printf 'positive\t%s\t%s\t%s\n' "$1" "$2" "$3" | "$cli" -batch -
}
[[ $(batch Bool - '!has(dyn(1u).x)') == *'cel_has?% (1 : UInt64) x'* ]]
[[ $(batch Bool - '!has(dyn(1).x)') == *'cel_has?% (1 : Int64) x'* ]]
outside() {
  local domain=$1 msg
  shift
  if msg=$(batch "$@" 2>&1); then
    echo "accepted out-of-domain expression $3" >&2
    exit 1
  fi
  [[ $msg == *"outside $domain range"* ]] || { echo "$msg" >&2; exit 1; }
}

# Preserve each transition through a message, an array or a map.
for item in 'items[*]' 'items[]'; do
  outside Int32 Order "field=$item.qty:int32" 'this.items[0].qty < 3000000000'
  out=$(batch Order "field=$item.qty:int32" 'this.items[0].qty > 0')
  [[ $out == *'cel_field% (lookup.get h) qty (Int32)'*'Cel.ScalarOrder.compare? result_1 (0 : Int64)).map (· == .gt)'* ]]
  out=$(batch Order "field=$item.enabled:bool" 'this.items.all(i, !i.enabled)')
  [[ $out == *'cel_field% i enabled (Bool)'*'Cel.Argument.get? (β := Bool) (Cel.Operand.promote result_1)'*'decide (¬result_2)'* ]]
done
# The element type alone cannot tell us whether a field has a default getter.
out=$(batch 'Array CelTest.Line' 'field=enabled:bool' 'this.all(i, !i.enabled)')
[[ $out == *'∀ i ∈ x'*'cel_field% i enabled (Bool)'*'Cel.Argument.get? (β := Bool) (Cel.Operand.promote result)'*'decide (¬result_1)'* ]]
outside Int32 Order 'field=shop.items[*].child.qty:int32' "this.shop.items['k'].child.qty > 2147483648"
outside Int32 Order 'field=pages[][*].qty:int32' "this.pages[0]['k'].qty > 2147483648"
outside Int32 Order 'field=Order.lines[].qty:int32' 'this.Order.lines[0].qty < 3000000000'
outside Int32 Order 'field=by_name[]:string,field=by_name[*].qty:int32' 'this.by_name.k.qty > 2147483648'
outside Int32 CelTest.Cart 'field=by_name[*].qty:int32' 'this.by_name.k.qty > 2147483648'
outside Int32 'Array (Std.HashMap String Order)' 'field=[][*].items[*].qty:int32' \
  "this[0]['k'].items.all(i, i.qty > 2147483648)"
outside Int32 '(Array) Int32' - 'this[0] < 3000000000'
outside Int32 '(Std.HashMap) String Int32' - "this['k'] < 3000000000"
outside Int32 '((Std.HashMap) String) Int32' - "this['k'] < 3000000000"
outside UInt32 UInt32 - 'this in {4294967296u: true}'
outside UInt32 UInt32 - 'this in dyn([4294967296u])'
outside Int32 Int32 - 'this in dyn(dyn({-2147483649: true}))'
outside Int32 Int32 - 'this in dyn([2147483648])'
batch UInt32 - 'this in dyn({4294967295u: true})' >/dev/null
batch Int32 - 'this in dyn([-2147483648, 2147483647])' >/dev/null

# A string-key selection keeps the spelling of the key, including names
# which would be sanitized on a protobuf message.
map_type='Prod (Std.HashMap String String) Bool'
for flags in 'field=fst[]:string,field=fst[*]:string' 'field=fst[*]:string'; do
  [[ $(batch "$map_type" "$flags" "this.fst.k == 'ok'") == *'cel_field% x fst '*'Cel.CelEq.equal? ((Cel.HintedLookup.get? result "k").get h) "ok") else none)) = some true'* ]]
  [[ $(batch "$map_type" "$flags" 'has(this.fst.encode)') == *'cel_field% x fst '*'(cel_has?% result encode))) = some true'* ]]
done
out=$(batch CelTest.Cart 'field=by_name[*].qty:int32' 'has(this.by_name.k)')
[[ $out == *'cel_field% x by_name '*'(cel_has?% result k))) = some true'* ]]

for flags in 'field=fst[]:int32' 'field=fst[*]:int32'; do
  carrier='Prod (Array Int32) Bool'
  [[ $(batch "$carrier" "$flags" '[1 - 2] != this.fst') == *'cel_field% x fst '*'Cel.CelEq.equal? #[((1 : Int64) - (2 : Int64))] result))) = some false'* ]]
  [[ $(batch "$carrier" "$flags" 'this.fst == [1 - 2]') == *'cel_field% x fst '*'Cel.CelEq.equal? result #[((1 : Int64) - (2 : Int64))]))) = some true'* ]]
  out=$(batch "$carrier" "$flags" 'this.fst.all(v, v + 4294967296 == 0)')
  [[ $out == *'Cel.Arithmetic.eval? (op := .add) (Cel.Operand.promote v) (4294967296 : Int64)).bind'* ]]
  outside Int32 "$carrier" "$flags" 'this.fst[0] < 4294967296'
done
# Only [] fixes the iterator's storage. A lone [*] fixes indexed reads
# but can describe a map with arbitrarily wide keys.
for expr in 'this.fst.all(v, v < 4294967296)' 'this.fst.all(v, v + v + 1 == 2 && v < 4294967296)'; do
  outside Int32 "$carrier" 'field=fst[]:int32' "$expr"
  [[ $(batch "$carrier" 'field=fst[*]:int32' "$expr") == *'Cel.ScalarOrder.compare? v (4294967296 : Int64)'* ]]
done
outside UInt32 'Prod (Std.HashMap UInt32 Int32) Bool' 'field=fst[]:uint32,field=fst[*]:int32' \
  'this.fst.all(k, k == 4294967296u)'
outside Int32 'Prod (Std.HashMap UInt32 Int32) Bool' 'field=fst[*]:int32' \
  'this.fst.all(k, k + k == 2u && this.fst[k] < 2147483648)'
[[ $(batch 'Prod Int64 Bool' - '[].map(i, this).size() == 0') == *'(#[] : Array (Prod Int64 Bool))'* ]]
[[ $(batch 'Prod Int64 Bool' - '[[]].all(xs, [].all(i, xs == [this]))') == *'(#[] : Array (Prod Int64 Bool))'* ]]
for name in x row; do
  out=$(printf '%s\tInt64\t-\tthis > 0\n' "$name" | "$cli" -batch - -var "$name")
  [[ $out == *"example (${name}_1 : Int64) : Decidable ($name ${name}_1)"* ]]
done
for name in Prod Array List Std HashMap Option Int32 Int64 UInt32 UInt64 Float Float32 \
            String Bool ByteArray Decidable CelTest Cart; do
  out=$(printf 'p\tProd CelTest.Cart Bool\t-\t[[]].all(xs, [].all(i, xs == [this]))\n' |
    "$cli" -batch - -var "$name")
  [[ $out == *"abbrev p (${name}_1 : Prod CelTest.Cart Bool)"* ]]
done

# A field hint leaves the Lean storage open through a binder or a conditional.
out=$(batch 'Prod (Option (Array Int32)) Bool' 'field=fst[]:int32' '[this.fst].all(xs, xs.exists(v, true))')
[[ $out == *'Cel.Iteration.items? xs'*'Cel.quantify false'* ]]
out=$(batch 'Prod (Option Bool) Bool' 'field=fst:bool' 'true ? this.fst : false')
[[ $out == *'Cel.LiteralElement.pack?'*'Cel.Argument.get? (β := Bool)'* ]]
out=$(batch 'Prod Int64 Bool' 'field=fst:int64' '[{3: 3}, {this.fst: 1, 2: 2}].size() == 2')
[[ $out == *'Cel.LiteralElement.pack?'*'.bind '*'Cel.LiteralKey.of?'*'Cel.LiteralElement.pack?'*'.bind '* ]]
# Packing a list or a map can introduce an Option around the whole
# receiver. Lean's own membership on that Option would visit it once.
for receiver in '(this ? dyn([1, true]) : dyn([2, false]))' \
                '(this ? dyn({1: 1, 3: true}) : dyn({2: 2, 3: false}))'; do
  for op in all exists exists_one map filter; do
    expr="$receiver.$op(i, i == 1)"
    if [[ $op == map || $op == filter ]]; then expr+=".size() > 0"; fi
    out=$(batch Bool - "$expr")
    [[ $out == *'Cel.Iteration.items?'* && $out != *' ∈ '* ]]
  done
done
out=$(batch 'Prod (Array (Option Bool)) Bool' 'field=fst[*]:bool' \
  'this.fst.all(i, [false, [(true ? i : false)][0]].size() == 2)')
[[ $out == *'Cel.HintedLookup.get?'*'Cel.Argument.get? (β := Bool)'* ]]
# Both spellings of containment must compare at CEL width.
out=$(batch 'Prod (Array (Option Int32)) Bool' 'field=fst[]:int32' 'this.fst.contains(1 + 1)')
[[ $out == *'Cel.InMembership.search? result ((1 : Int64) + (1 : Int64))'* ]]
test "$out" = "$(batch 'Prod (Array (Option Int32)) Bool' 'field=fst[]:int32' '1 + 1 in this.fst')"
while read -r ty kind needle; do
  carrier="Prod (Array $ty) Bool"
  flags="field=fst[]:$kind"
  out=$(batch "$carrier" "$flags" "this.fst.contains($needle)")
  test "$out" = "$(batch "$carrier" "$flags" "$needle in this.fst")"
done <<'EOF'
Int32 int32 1 + 1
UInt32 uint32 1u + 1u
Float32 float 1.0 + 1.0
EOF
carrier='Prod (Array (Array Int32)) Bool'
flags='field=fst[*][*]:int32'
out=$(batch "$carrier" "$flags" 'this.fst.contains([1 - 2])')
[[ $out == *'cel_field% x fst '*'Cel.ContainsReceiver.contains? result'* ]]
[[ $(batch "$carrier" "$flags" '[1 - 2] in this.fst') == *'cel_field% x fst '*'Cel.InMembership.search? result'* ]]

# Core Lean notation and escaped identifiers must survive in the binder.
for ty in 'Prod Int64 (Int64 × Int64)' 'Prod Int64 «end»' 'Prod Int64 (Int64 → Int64)' \
          'Prod Int64 «name with )»' 'Int64 × Int64' 'Prod Int64 { n : Nat // n > 0 }'; do
  out=$(printf 'p\t%s\tfield=fst:int64\tthis.fst > 0\n' "$ty" | "$cli" -batch -)
  [[ $out == *"abbrev p (x : $ty) : Prop := "*'cel_field% x fst (Int64)'*'Cel.ScalarOrder.compare? result (0 : Int64)).map (· == .gt)'* ]]
done
out=$(printf 'p\tArray (Prod Int64 «end»)\tfield=[].fst:int64\tthis.all(i, i.fst > 0)\n' |
  "$cli" -batch -)
[[ $out == *'Array (Prod Int64 «end»)'*'cel_field% i fst (Int64)'*'Cel.ScalarOrder.compare? result (0 : Int64)).map (· == .gt)'* ]]
out=$(printf "p\tStd.HashMap String (Prod Int64 (Int64 × Int64))\tfield=[*].fst:int64\tthis['k'].fst > 0\n" |
  "$cli" -batch -)
[[ $out == *'Std.HashMap String (Prod Int64 (Int64 × Int64))'*'cel_field% ((Cel.HintedLookup.get? x "k").get h) fst (Int64)'*'Cel.ScalarOrder.compare? result (0 : Int64)).map (· == .gt)'* ]]

# The type column can name a package-less message even when the same
# token denotes a well-known scalar in a domain flag.
for name in duration timestamp; do
  out=$(printf 'typed\t%s\tfield=n:uint32\tthis.n > 0u\n' "$name" | "$cli" -batch -)
  [[ $out == *"abbrev typed (x : $name) : Prop := "*'cel_field% x n (UInt32)'*'Cel.ScalarOrder.compare? result (0 : UInt64)).map (· == .gt)'* ]]
done

# Every Unicode White_Space character at the standalone input boundary.
for cp in 000{9,a,b,c,d} 0020 0085 00a0 1680 200{0..9} 200a 2028 2029 202f 205f 3000; do
  LC_ALL=C.UTF-8 printf -v ch '%b' "\\u$cp"
  if msg=$(printf '%s' "$ch" | "$cli" 2>&1); then exit 1; else test "$?" = 2; fi
  test "$msg" = 'cel2lean: no expression given'
done
for cp in 001c 180e 200b feff; do
  LC_ALL=C.UTF-8 printf -v ch '%b' "\\u$cp"
  if msg=$(printf '%s' "$ch" | "$cli" 2>&1); then exit 1; else test "$?" = 1; fi
  test "$msg" != 'cel2lean: no expression given'
done
# U+00A0 and U+2003 around the row, individual fields and flags.
space=$'\xc2\xa0\xe2\x80\x83'
out=$(printf '%s\n%s# note\n%s\t%s\t%s\t%s\n' "$space" "$space" \
  "${space}positive$space" "${space}Prod Int64 Int64$space" \
  "field=fst:int64,${space}nodec$space" "${space}this.fst > 0$space" |
  "$cli" -batch - -import "${space}Test.CelTypes$space")
[[ $out == *"import Test.CelTypes"*'abbrev positive (x : Prod Int64 Int64) : Prop := '*'cel_field% x fst (Int64)'*'Cel.ScalarOrder.compare? result (0 : Int64)).map (· == .gt)'* ]]
[[ $out != *"Decidable"* ]]

reject() {
  if "$cli" "$@" > /dev/null 2>&1; then
    echo "unexpected success for $*" >&2
    exit 1
  fi
}
reject < /dev/null
reject -json= true
reject -json=yes true
reject -json=tRuE true
reject 'this' 'another'
reject 'now == this'
for op in == '!='; do
  for pair in "1 $op 'a'" "'a' $op 1"; do
    reject -batch - < <(printf 'staticPair\tInt64\t-\t%s\n' "$pair")
  done
  [[ $(batch Int64 - "dyn(1) $op 'a'") == *'Cel.CelEq.equal?'* ]]
done
# Standalone output has no enclosing Lean type to resolve a map key.
for key in 'this' 'dyn(this)' 'this.fst' 'dyn(this.fst)' '[][0]' '{}[0]' 'dyn([][0])' 'dyn({}[0])'; do
  for expr in "{$key: 1}.size() == 1" "dyn({$key: 1}) != null"; do
    if out=$("$cli" -json "$expr" 2>&1); then
      echo "accepted unresolved standalone key in $expr" >&2
      exit 1
    fi
    [[ $out == *'invalid map key unknown'* ]]
  done
done
for key in 0 1u true "'x'" "dyn('x')" "(true ? [][0] : 1)"; do
  "$cli" -json "{$key: 1}.size() == 1" >/dev/null
done
for op in '<' '<=' '>' '>=' '==' '!='; do
  reject "[[]].all(xs, xs.all(k, k $op k && {k: 1}.size() == 1))"
  reject "[[]].all(xs, xs.all(k, {dyn(k): 1}.size() == 1 && k $op k))"
  "$cli" -json "[[]].all(xs, xs.all(k, k $op 1 && {k: 1}.size() == 1))" >/dev/null
done
reject '[[]].all(xs, xs.all(k, k < k && {k + k: 1}.size() == 1))'
reject '[[]].all(xs, xs.all(k, xs.all(j, j < k && {k: 1}.size() == 1)))'
for expr in '{this.fst: 1}.size() == 1' '{this.fst: 1} != null' 'dyn({dyn(this.fst): 1}) != null'; do
  [[ $(batch 'Prod ByteArray Bool' - "$expr") == *'Cel.MapKeyValid.key?'* ]]
done
# Optional storage still has the hinted CEL domain after composition.
out=$(batch 'Prod (Option Int64) Bool' 'field=fst:int64' '{this.fst + 1: 1} != null')
[[ $out == *'Cel.Arithmetic.eval? (op := .add)'*'.bind '*'Cel.MapKeyValid.key?'*'.bind '* ]]
out=$(batch CelTest.WithAlias 'field=label:string' "{this.label + 'x': 1} != null")
[[ $out == *'Cel.Arithmetic.eval? (op := .add)'*'.bind '*'Cel.MapKeyValid.key?'*'.bind '* ]]
for expr in "[this.fst, 0][0].endsWith('x')" "[this.fst, 0][0] == 'x'"; do
  reject -batch - < <(printf 'bad\tProd (Option Int64) Bool\tfield=fst:int64\t%s\n' "$expr")
done
# An open key leaves the constraints between the remaining keys intact.
for keys in "this.fst: 1, 'x': 2, 3: 4" "'x': 1, this.fst: 2, 3: 4" "3: 1, 'x': 2, this.fst: 4"; do
  reject -batch - < <(printf 'bad\tProd String Bool\t-\t{%s}.size() == 3\n' "$keys")
done
reject 'dyn(9223372036854775807) + 1 > 0'
reject 'dyn(dyn(0u)) - 1u == 18446744073709551615u'
reject 'dyn(4611686018427387904) * 2 == 0'
# The null operand's computation must not hide a bad expression on either side.
for operand in '(this.missing == 1)' '(this == 1)' 'has(this.missing)' 'dyn(this.missing)'; do
  for null in 'null' '[null][0]' 'dyn([null][1])' '[1].map(i, null)[0]' '(true ? [null][0] : null)'; do
    for op in '==' '!='; do
      for expr in "$operand $op $null" "$null $op $operand"; do
        reject "$expr"
        reject -batch - < <(printf 'invalid\tProd Int64 Bool\t-\t%s\n' "$expr")
      done
    done
  done
done
for name in startsWith endsWith contains; do
  reject "$name(this, 'a')"
  reject -batch - < <(printf "bad\tString\t-\t%s(this, 'a')\n" "$name")
done
reject 'this.string()'
# A dynamic value does not make the keys of a literal map dynamic.
for m in "{'x':dyn(1)}" "(true ? {'x':dyn(1)} : {'x':1})"; do
  for expr in "1 in $m" "$m[1] == 1"; do
    reject -batch - < <(printf 'invalid\tInt32\t-\t%s\n' "$expr")
  done
done
# type() has no translation in the supported dialect. A sparse binder
# cannot make an unsupported conversion admissible.
reject 'type(this) == string'
reject -batch - < <(printf 'bad\tProd (Std.HashMap String Int32) Bool\tfield=fst[*]:int32\tthis.fst.all(k, type(k) == type(k))\n')
reject 'this.matches(this)'
reject 'this.matches("(?i)a")'
reject -batch - < <(printf 'bad\tArray (Prod Int64 Int64\t-\ttrue\n')
reject -batch - < <(printf 'bad\tProd Int64 Int64)\t-\ttrue\n')
for ty in '' '  ' 'Prod Int64 «end' 'Prod Int64 (Int64 ×)' 'Prod Int64 (Int64 →)' \
          'Array (Prod Int64 {x : Nat // x > 1])' 'Int64 --' $'Prod\x01Int64' \
          $'Prod\rInt64' $'Prod\nInt64' $'Prod\x7fInt64' $'Prod\xe2\x80\xa8Int64'; do
  reject -batch - < <(printf 'bad\t%s\t-\ttrue\n' "$ty")
done
reject -batch - < <(printf 'bad\tString\t-\tthis\n')
reject -batch - < <(printf '_root_\tInt64\t-\tthis > 0\n')
reject -batch - -namespace _root_ < <(printf 'ok\tInt64\t-\tthis > 0\n')
reject -batch - < <(printf 'x\tInt64\t-\tthis > 0\n%.0s' 1 2)
reject -batch - < <(printf 'x\tUInt32\tdom=unknown\tthis >= 0\n')
reject -batch - < <(printf 'x\tUInt32\t-\tthis == -1\n')
for member in "'x' in xs" "xs.contains('x')"; do
  for body in "v < this && $member" "$member && v < this"; do
    reject -batch - < <(printf 'bad\tInt64\t-\t[[]].all(xs, xs.all(v, %s))\n' "$body")
  done
done
for body in 'has(this.by_name.k) && this.by_name.all(k, k + 1 > 0)' \
            'this.by_name.all(k, k + 1 > 0) && has(this.by_name.k)'; do
  reject -batch - < <(printf 'bad\tCelTest.Cart\tfield=by_name[*].qty:int32\t%s\n' "$body")
done
# Supplying key and value paths keeps map operations distinct from
# sequence operations, even when both types are the same.
reject -batch - < <(printf "x\t%s\tfield=fst[]:string,field=fst[*]:string\tthis.fst.contains('ok')\n" "$map_type")
reject -batch - < <(printf "x\t%s\tfield=fst[*]:string\tthis.fst.contains('ok')\n" "$map_type")
reject -batch - < <(printf "x\t%s\tfield=fst[*]:string\tthis.fst.contains('ok') != null\n" "$map_type")
reject -batch - < <(printf "x\tStd.HashMap String String × Bool\tfield=fst[*]:string\tthis.fst.contains('ok')\n")
reject -batch - < <(printf 'x\tProd (Std.HashMap Int32 Int32) Bool\tfield=fst[]:int32,field=fst[*]:int32\thas(this.fst.k)\n')
reject -batch - < <(printf 'x\tArray String\t-\thas(this.k)\n')
for index in 'null' '[0]' '{"k": 1}'; do
  reject -batch - < <(printf 'x\tProd (Array Int32) Bool\tfield=fst[*]:int32\tthis.fst[%s] == 7\n' "$index")
done
reject -batch - < <(printf 'x\tProd (Array Int32) Bool\tfield=fst[*]:int32\tthis.fst.all(v, v + 1.0 > 0.0)\n')
