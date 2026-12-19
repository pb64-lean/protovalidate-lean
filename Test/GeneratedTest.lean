module

-- The projection tests unfold generated getters. Import Protovalidate.Validator
-- as generated modules do so pv_cel must work with its public definitions.
import all EdgesValid.carriers
import all EdgesValid.collections
import all EdgesValid.collision
import all EdgesValid.edges
import all EdgesValid.groups
import all EdgesValid.imported
import all EdgesValid.keywords
import Protovalidate.Validator

open regression.v1

-- Keep equality propositional when both operands are total, including
-- when the inputs to equality come from different Boolean operators.
pv_cel sameRange (Int64) "(this > 0 && this < 2) == (this == 1)" []
pv_cel agree (Array Int64) "this.all(i, i > 0) == this.exists(j, j > 0)" []
pv_cel checkedIndex (Array Int64) "this.all(i, i > 0) == (1 / this[0] > 0)" []
pv_cel lookupBranches (Array Int64)
  "this[0] > 0 ? this[1] > 0 : this[2] > 0" []
pv_cel strictList (Array Int64)
  "![(this[0] > 0) == (this[1] > 0)].all(v, v) && this[2] > 0" []
pv_cel reservedNames (Array Int64)
  "this.all(_root_, this.all(Nat, [Nat <= this[0] && _root_ <= this[0]].all(id, id)))" []
pv_cel nestedGuard (Int64) "![![!(10 / this > 0)].all(i, i)].all(i, i)" []
-- Empty literals inherit the opposite carrier recursively, preserving its
-- concrete numeric width and the original order of the source arguments.
pv_cel emptyStrings (Array String) "this == []" []
pv_cel emptyStringsLeft (Array String) "[] == this" []
pv_cel emptyInts (Array Int32) "[] != this" []
pv_cel emptyMap (Std.HashMap String UInt32) "this != {}" []
pv_cel emptyMapLeft (Std.HashMap String UInt32) "{} != this" []
pv_cel nestedEmpty (Int64) "[[]] == [[\"\"]]" []
pv_cel emptyRows (Array (Array UInt32)) "[[]] == this" []
pv_cel emptyMaps (Array (Std.HashMap String Int64)) "this != [{}]" []
pv_cel emptyInnerMap (Std.HashMap String (Std.HashMap String Int32)) "this == {'a': {}}" []
pv_cel nestedEmptyMaps (Int64) "[{'a': [1u]}] != [{'a': []}]" []
pv_cel indexed (Array String) "this == [[]][0]" []
pv_cel indexedLeft (Array String) "[[]][0] == this" []
pv_cel mapped (Array (Array String)) "this == [1].map(i, [])" []
pv_cel mappedLeft (Array (Array String)) "[1].map(i, []) == this" []
pv_cel filtered (Array (Array String)) "this == [[]].filter(i, i == [])" []
pv_cel filteredLeft (Array (Array String)) "[[]].filter(i, [] == i) == this" []
pv_cel emptyKey (String) "this in {}" []
pv_cel conditionalRight (Array String) "this == (true ? [] : [])" []
pv_cel conditionalLeft (Array String) "(false ? [] : []) == this" []
pv_cel indexedByKey (Array String) "this == {'k': []}['k']" []
pv_cel conditionalMap (Std.HashMap String (Array UInt32)) "(true ? {'a': []} : {}) == this" []
pv_cel conditionalEmptyKey (String) "this in (true ? {} : {})" []
pv_cel filteredMapResult (Array (Array String)) "this == [1].map(i, i > 0, [])" []
pv_cel mappedBranch (Array (Array String)) "this == [[]].map(i, i == [] ? i : [])" []
pv_cel mappedEntry (Array (Std.HashMap String (Array String))) "[[]].map(i, {'k': i}) == this" []
-- The iterator body alone can fix a carrier, even for a later identity map.
pv_cel bodyOnly (Array String) "[[]].filter(i, i == this) == []" []
pv_cel bodyOnlyLeft (Array String) "[] == [[]].filter(i, i == this)" []
pv_cel afterFilter (Array String) "[[]].filter(i, i == this).map(i, i) == []" []
pv_cel afterFilterLeft (Array String) "[] == [[]].map(i, i == this, i)" []
-- Constraints cross comprehension boundaries in both directions.
pv_cel nestedFilters (Array String)
  "[[]].filter(i, [i] == [[]].filter(j, j == this)) == []" []
pv_cel nestedFiltersLeft (Array String)
  "[] == [[]].filter(i, [i] == [[]].filter(j, j == this))" []
pv_cel tripleFilters (Array String)
  "[[]].filter(i, [i] == [[]].filter(j, [j] == [[]].filter(k, k == this))) == []" []
pv_cel nestedMapBody (Array String)
  "[[]].filter(i, [i] == [[]].map(j, j == this, j)).map(i, i) == []" []
pv_cel nestedMapBodyLeft (Array String)
  "[] == [[]].filter(i, [i] == [[]].map(j, j == this, j)).map(i, i)" []
pv_cel selectedMap (Array String)
  "this == dyn({'a': {'k': [[]].map(i, i)}}.a).k[0]" []
pv_cel selectedMapLeft (Array String)
  "{'a': {'k': [[]].map(i, i)}}.a.k[0] == this" []
pv_cel combinedFilters (Array String)
  "[[]].filter(i, [] == [[]].filter(j, [i] == [j] && j == this)) == []" []
pv_cel nestedMapIndex (Array String)
  "[[]].map(i, [i] == [[]].map(j, j == this, j), i)[0] == this" []
pv_cel nestedFilterIndex (Array String)
  "this == [[]].filter(i, [i] == [[]].filter(j, j == this))[0]" []
-- Both operands of an order can be unresolved, even after linking the
-- iterator to its siblings. Unvisited predicates cannot supply a list or map.
pv_cel orderedSelf (Int64)
  "[[].filter(i, i == [1]), [].filter(j, j == this)].all(xs, xs.all(v, v <= v))" []
pv_cel orderedSelfLt (Int64)
  "[[].filter(i, i == [1]), [].filter(j, j == this)].all(xs, xs.all(v, v < v))" []
pv_cel orderedSelfGe (Int64)
  "[[].filter(i, i == [1]), [].filter(j, j == this)].all(xs, xs.all(v, v >= v))" []
pv_cel orderedSelfGt (Int64)
  "[[].filter(i, i == [1]), [].filter(j, j == this)].all(xs, xs.all(v, v > v))" []
pv_cel orderedSelfRev (Int64)
  "[[].filter(j, j == this), [].filter(i, i == [1])].all(xs, xs.all(v, v <= v))" []
pv_cel orderedSelfRevLt (Int64)
  "[[].filter(j, j == this), [].filter(i, i == [1])].all(xs, xs.all(v, v < v))" []
pv_cel orderedSelfRevGe (Int64)
  "[[].filter(j, j == this), [].filter(i, i == [1])].all(xs, xs.all(v, v >= v))" []
pv_cel orderedSelfRevGt (Int64)
  "[[].filter(j, j == this), [].filter(i, i == [1])].all(xs, xs.all(v, v > v))" []
pv_cel orderedUnbound (Int64) "[[]].all(xs, xs.all(v, v > v))" []
pv_cel orderedMapHint (Int64)
  "[[].filter(i, i == {'k': 1}), [].filter(j, j == this)].all(xs, xs.all(v, v <= v))" []
pv_cel orderedPair (Int64) "[[]].all(xs, [[]].all(ys, xs.all(a, ys.all(b, a < b))))" []
pv_cel orderedPairReversed (Int64) "[[]].all(xs, [[]].all(ys, xs.all(a, ys.all(b, b >= a))))" []
pv_cel orderedPairHint (Int64)
  "[[].filter(i, i == [1]), [].filter(j, j == this)].all(xs, [[]].all(ys, xs.all(a, ys.all(b, a < b))))" []
pv_cel orderedKey (Int64) "[{}].all(m, m.all(k, k >= k))" []
-- A null comparison leaves the element carrier open for the live literal.
pv_cel nestedNullStorage (Int64) "[[]].all(xs, xs != [[null]] && [xs, [[this]]].size() == 2)" []
pv_cel nestedNullStorageRev (Int64) "[[]].all(xs, [xs, [[this]]].size() == 2 && [[null]] != xs)" []
pv_cel nestedNullValue (Int64)
  "[[]].all(xs, xs != [[null]] && {'a': xs, 'b': [[this]]}.size() == 2)" []
pv_cel nestedNullValueRev (Int64)
  "[[]].all(xs, {'a': [[this]], 'b': xs}.size() == 2 && [[null]] != xs)" []
pv_cel nestedNullMapHint (Int64)
  "[{}].all(m, m != {'x': [null]} && [m, {'x': [this]}].size() == 2)" []
pv_cel nestedNullMapHintRev (Int64)
  "[{}].all(m, [{'x': [this]}, m].size() == 2 && {'x': [null]} != m)" []
pv_cel nestedNullIndex (Int64) "[[]].all(xs, xs != [[null]] && [xs, [[this]]][1][0][0] == this)" []
pv_cel nestedNullDeeper (Int64)
  "[[]].all(xs, xs != [{'x': [null]}] && [xs, [{'x': [this]}]].size() == 2)" []
pv_cel nestedNullDynamic (Int64)
  "[[]].all(xs, dyn([[null]]) != xs && [xs, [[this]]].size() == 2)" []
pv_cel nullListLeaf (Int64)
  "[[]].all(xs, xs != [null] && [xs, [[this]]].size() == 2)" []
pv_cel nullMapLeaf (Int64)
  "[[]].all(xs, [[{'x': this}], xs].size() == 2 && dyn([null]) != xs)" []
pv_cel nullMapListLeaf (Int64)
  "[{}].all(m, m != {'x': null} && [m, {'x':[this]}].size() == 2)" []
pv_cel nullDeepLeaf (Int64)
  "[[]].all(xs, xs != [[null]] && [xs, [[[this]]]].size() == 2)" []
pv_cel nullIndexStorage (Int64)
  "[[]].all(xs, xs != [[null]] && [xs[0], [this]].size() == 2)" []
pv_cel nullIndexMask (Int64)
  "[[]].all(xs, [xs[0], [this]].size() == 2 || xs != dyn([[null]]))" []
pv_cel nullSelectStorage (Int64)
  "[{}].all(m, m != {'x':[null]} && [m.x, [this]].size() == 2)" []
pv_cel nullSelectMask (Int64)
  "[{}].all(m, [m.x, [this]].size() == 2 || m != dyn({'x':[null]}))" []
-- Computed nulls carry guards. Losing either guard changes the error rail.
pv_cel computedNull (Int64) "[null][0] == this" []
pv_cel computedNullRev (Int64) "this != [null][0]" []
pv_cel computedNullNe (Int64) "[null][0] != this" []
pv_cel computedNullEqRev (Int64) "this == [null][0]" []
pv_cel computedNullErr (Int64) "[null][1] == this" []
pv_cel computedNullErrNe (Int64) "this != [null][1]" []
pv_cel computedNullTwice (Int64) "[null][0] == [null][0]" []
pv_cel computedNullTwiceNe (Int64) "[null][0] != [null][0]" []
pv_cel computedNullLiteral (Int64) "[null][0] == null" []
pv_cel computedNullLiteralRev (Int64) "null != [null][0]" []
pv_cel computedNullRightMiss (Int64) "[null][0] == [null][1]" []
pv_cel computedNullLeftMiss (Int64) "[null][1] != [null][0]" []
pv_cel computedNullGuard (Int64) "[null][0] != [this][1]" []
pv_cel computedNullGuardRev (Int64) "[this][1] == [null][0]" []
pv_cel computedNullMap (Int64) "[1].map(i, null)[0] == this" []
pv_cel computedNullFiltered (Int64) "this != [null].filter(k, true)[0]" []
pv_cel computedNullIf (Int64) "(true ? [null][0] : null) == this" []
pv_cel computedNullIfMiss (Int64) "(true ? [null][1] : null) != this" []
pv_cel computedNullIfSkip (Int64) "(false ? [null][1] : null) != this" []
pv_cel computedNullCond (Int64) "(this > 0 ? dyn(null) : this) == [null][0]" []
pv_cel computedNullDyn (Int64) "dyn(dyn([null][0])) != dyn(this)" []
pv_cel computedNullOmit (Int64) "[null][1] == this || this > 0" []
pv_cel computedNullLookup (Int64) "{'k': null}.k != this" []
pv_cel computedNullLookupErr (Int64) "this == {'k': null}.missing" []
pv_cel computedNullLookupMask (Int64) "this == {'k': null}.missing && false" []
-- Empty transforms preserve the declared message type, including escaped names.
pv_cel emptyProto (_root_.Box) "[].map(i, this).size() == 0" []
pv_cel emptyKeyword (_root_.«end») "{}.map(k, [this]).size() == 0" []
pv_cel emptyProtoChild (_root_.Box) "[].map(i, this.child).size() == 0" []
-- The inner traversal supplies the type but its predicate never runs.
pv_cel erasedList (_root_.Box) "[[]].all(xs, [].all(i, xs == [this]))" []
pv_cel erasedMap (_root_.«end») "[{}].all(m, {}.all(k, m == {'k': this}))" []
pv_cel erasedNested (_root_.Box) "[[]].all(xs, {}.exists(k, [{'k': this}] == xs))" []
pv_cel erasedChild (_root_.Box) "[{}].all(m, dyn([]).all(i, {'k': [this.child]} == m))" []
-- A type annotation inferred from the erased body is under the outer binder.
pv_cel shadowCarrier (_root_.Box) "[1].all(Box, [[]].all(xs, [].all(i, xs == [this])))" []
pv_cel shadowCarrierMap (_root_.Box) "[1].all(Std, [{}].all(m, {}.all(i, m == {'k': this.child})))" []
-- Every ordered operator, orientation and sibling order must infer the
-- visited comparison before the predicates over empty inputs.
pv_cel orderedSibling (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, this < v))" []
pv_cel orderedLeftLt (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, v < this))" []
pv_cel orderedRightLe (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, this <= v))" []
pv_cel orderedLeftLe (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, v <= this))" []
pv_cel orderedRightGt (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, this > v))" []
pv_cel orderedLeftGt (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, v > this))" []
pv_cel orderedRightGe (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, this >= v))" []
pv_cel orderedLeftGe (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, v >= this))" []
pv_cel orderedRevRightLt (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, this < v))" []
pv_cel orderedRevLeftLt (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, v < this))" []
pv_cel orderedRevRightLe (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, this <= v))" []
pv_cel orderedRevLeftLe (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, v <= this))" []
pv_cel orderedRevRightGt (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, this > v))" []
pv_cel orderedRevLeftGt (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, v > this))" []
pv_cel orderedRevRightGe (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, this >= v))" []
pv_cel orderedRevLeftGe (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs.all(v, v >= this))" []
pv_cel orderedRealLt (Int64) "[[].filter(i, i == 'x'), [2]].all(xs, xs.all(v, this < v))" []
pv_cel orderedRealGt (Int64) "[[2], [].filter(i, i == 'x')].all(xs, xs.all(v, v > this))" []
pv_cel orderedLiveString (String)
  "[[].filter(i, i == 0), [].filter(j, j == this)].all(xs, xs.all(v, this <= v))" []
pv_cel orderedPromoted (Int32)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs.all(v, v >= this))" []
pv_cel orderedError (Int64) "[].filter(i, i == dyn('x'))[0] > this" []
-- Null comparisons provide no key type. Actual nulls in collections and
-- map results have a singleton carrier in both the term and the certificate.
pv_cel nestedNullHint (Int64) "[].filter(i, [i] == [null]).size() == 0" []
pv_cel mapNull (Int64) "[].map(i, null).size() == 0" []
pv_cel mapListNull (Int64) "[].map(i, [null]).size() == 0" []
pv_cel nullListEmpty (Int64) "[null] == []" []
pv_cel emptyNullList (Int64) "[] != [null]" []
pv_cel nullKeyNested (Int64) "{}.all(k, [k] == [null])" []
pv_cel nullKeyFiltered (Int64) "{}.filter(k, [k] == [null]).size() == 0" []
pv_cel nullKeyReverse (Int64) "{}.exists(k, [null] != [k])" []
pv_cel nestedNullMap (Int64) "{}.all(k, {'x': k} == {'x': null})" []
pv_cel mapTableNull (Int64) "[].map(i, {'k': null}).size() == 0" []
pv_cel nestedNullEq (Int64) "[[null]] == [[]]" []
pv_cel nullLists (Int64) "[null] == [null]" []
pv_cel tableNullEq (Int64) "{'a': null} == {}" []
pv_cel nullMember (Int64) "null in [null]" []
pv_cel nestedNullMask (Int64) "[][0] == null || [null].size() == 1" []
pv_cel nonemptyNullMap (Int64) "[1].map(i, null).size() == 1" []
pv_cel emptyNullIndex (Int64) "[].map(i, null)[0] == null" []
pv_cel nullKeyTable (Int64) "{}.filter(k, {'k': [k]} == {'k': [null]}).size() == 0" []
pv_cel nullLiveHint (Int64) "[[].filter(i, [i] == [dyn(null)])].all(xs, xs.all(v, v > this))" []
pv_cel nullMapTransform (Int64) "{}.map(k, null).size() == 0" []
pv_cel nullIf (Int64) "(this > 0 ? [] : [null]) == []" []
pv_cel emptyNullMember (Int64) "null in []" []
pv_cel nullIndexRead (Int64) "[null][0] == null" []
pv_cel nullKeyOutside (Int64) "{}.filter(k, true) == [null]" []
pv_cel nullFirstComparison (Int64) "[[]].all(xs, xs.all(v, [v] == [null]))" []
pv_cel nullFirstEq (Int64) "([null] + []) == [null]" []
pv_cel emptyNullOutside (Int64) "[null] != {}.filter(k, k != null)" []
pv_cel nullListValue (Int64) "[null].all(i, i == null)" []
-- Here the key or element comes through a second iterator. The source
-- comparison remains in the certificate even if the inner input is empty.
pv_cel nullKeyListResult (Int64) "{}.filter(k,true) == [[null]]" []
pv_cel nullKeyMapResult (Int64) "{}.map(k,k) == [[null]]" []
pv_cel nullKeyIndirect (Int64) "[{}].all(m, m.all(k, [k] == [null]))" []
pv_cel nullKeyIndirectRev (Int64) "[{}].all(m, m.all(k, [null] != [k]))" []
pv_cel nullOrderLive (Int64) "[[]].all(xs, xs.all(v, [v] == [dyn(null)] && v < this))" []
pv_cel nullIndirectTable (Int64) "[{}].all(m, m.all(k, {'x':[k]} == {'x':[null]}))" []
pv_cel nullInFiltered (Int64) "null in [].filter(i, i == dyn('x'))" []
pv_cel nullInKeys (Int64) "null in {}.filter(k, true)" []
pv_cel nestedNullInKeys (Int64) "[null] in {}.map(k, [k])" []
pv_cel nullableKeys (Int64) "[{}].all(m, m.all(k, null in [k]))" []
pv_cel nullNullList (Int64) "[null] in [[null]]" []
pv_cel nullPair (Int64) "{'a': null} == {'a': null}" []
pv_cel nullLookup (Int64) "{'a': null}['a'] == null" []
pv_cel nullInEmptyMap (Int64) "null in {}" []
-- The visited consumer takes priority over predicates on empty inputs.
pv_cel siblingLive (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, xs == [this])" []
pv_cel siblingNeedle (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this)].all(xs, this in xs)" []
pv_cel siblingMember (Int64) "[this] in [[].filter(i, i == 'x'), [].filter(j, j == this)]" []
pv_cel siblingNested (Int64)
  "([[].filter(i, i == 'x'), [].filter(j, j == this)]).exists(xs, [this] == xs)" []
pv_cel siblingLiveRev (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, xs == [this])" []
pv_cel siblingNeedleRev (Int64)
  "[[].filter(j, j == this), [].filter(i, i == 'x')].all(xs, this in xs)" []
pv_cel siblingMemberRev (Int64) "[this] in [[].filter(j, j == this), [].filter(i, i == 'x')]" []
pv_cel siblingNestedRev (Int64)
  "([[].filter(j, j == this), [].filter(i, i == 'x')]).exists(xs, [this] == xs)" []
pv_cel structuralHint (Int64) "[[].filter(i, [i, 'x'].size() == 2)].all(xs, xs == dyn([this]))" []
pv_cel siblingTable (Int64)
  "{'a': [].filter(i, i == 'x'), 'b': [].filter(j, j == this)}.a == [this]" []
pv_cel liveSiblingBranch (Int64)
  "(this > 0 ? [].filter(i, i == 'x') : [].filter(j, j == dyn(this))) == [this]" []
pv_cel emptyLive (Int64)
  "[[].filter(i, i == 'x'), [].filter(j, j == this), [this]].exists(xs, this in xs)" []
-- Comparing with null constrains presence, never an empty collection's storage type.
pv_cel nullKeys (Int64) "{}.all(k, k != null)" []
pv_cel nullFilter (Int64) "[].filter(i, i != null).size() == 0" []
pv_cel nullIndex (Int64) "[][0] != null" []
pv_cel nullKeysEq (Int64) "{}.all(k, k == null)" []
pv_cel nullFilterEq (Int64) "[].filter(i, i == null).size() == 0" []
pv_cel nullIndexEq (Int64) "[][0] == null" []
pv_cel nullKeysRev (Int64) "{}.all(k, null != k)" []
pv_cel nullFilterRev (Int64) "[].filter(i, null != i).size() == 0" []
pv_cel nullIndexRev (Int64) "null != [][0]" []
pv_cel nullKeysEqRev (Int64) "{}.all(k, null == k)" []
pv_cel nullFilterEqRev (Int64) "[].filter(i, null == i).size() == 0" []
pv_cel nullIndexEqRev (Int64) "null == [][0]" []
pv_cel nullKeyDyn (Int64) "dyn({}).all(k, dyn(k) != dyn(null))" []
pv_cel nullInMap (Int64) "dyn(null) == {}['a']" []
pv_cel nullMissMasked (Int64) "[][0] != null || this == 1" []
pv_cel nullMissUnmasked (Int64) "dyn(null) == dyn([][0]) || this == 2" []
pv_cel nullSecond (Int64) "[].filter(i, i != null && i == dyn(this)).size() == 0" []
pv_cel nullAfterEmpty (Int64) "[].filter(i, i != null)[0] == null" []
-- Only member candidates, including keys of wrapped maps, use the subject's domain.
pv_cel memberLargeMap (UInt32) "this in {4294967295u: true}" []
pv_cel memberLargeDyn (UInt32) "this in dyn(dyn([4294967295u]))" []
pv_cel memberDynMap (UInt32) "this in dyn({dyn(4294967295u): false})" []
pv_cel memberSmallMin (Int32) "this in dyn([-2147483648, 2147483647])" []
pv_cel memberSmallMax (Int32) "this in dyn(dyn({-2147483648: 0, 2147483647: 1}))" []
pv_cel memberValue (UInt32) "this in {1u: 4294967296u}" []
-- Iterator demands from opposite sides of equality can disagree on signedness.
-- Rebuild the enclosing literal or comprehension using the chosen iterator.
pv_cel mixedDemand (Array Int64)
  "[[]].filter(i, i == this && [i] == dyn([[1u]])) == []" []
pv_cel mixedDemandFirst (Array Int64)
  "[[]].filter(i, [i] == dyn([[1u]]) && i == this) == []" []
pv_cel mixedDemandLeft (Array Int64)
  "[[]].filter(i, this == i && dyn([[1u]]) == [i]) == []" []
pv_cel mixedDemandLeftFirst (Array Int64)
  "[] == [[]].filter(i, dyn([[1u]]) == [i] && this == i)" []
pv_cel mapDemand (Array Int64)
  "[[]].filter(i, i == this && {'a': i} == dyn({'a': [1u]})) == []" []
pv_cel mapDemandFirst (Array Int64)
  "[[]].filter(i, {'a': i} == dyn({'a': [1u]}) && i == this) == []" []
pv_cel mapDemandLeft (Array Int64)
  "[[]].filter(i, this == i && dyn({'a': [1u]}) == {'a': i}) == []" []
pv_cel mapDemandLeftFirst (Array Int64)
  "[] == [[]].filter(i, dyn({'a': [1u]}) == {'a': i} && this == i)" []
pv_cel mapIterator (Std.HashMap String Int64)
  "[{}].filter(i, i == this && [i] == dyn([{'k': 1u}])) == []" []
pv_cel mapIteratorFirst (Std.HashMap String Int64)
  "[{}].filter(i, [i] == dyn([{'k': 1u}]) && i == this) == []" []
pv_cel mapIteratorLeft (Std.HashMap String Int64)
  "[{}].filter(i, this == i && dyn([{'k': 1u}]) == [i]) == []" []
pv_cel mapIteratorLeftFirst (Std.HashMap String Int64)
  "[] == [{}].filter(i, dyn([{'k': 1u}]) == [i] && this == i)" []
pv_cel mapIteratorMatch (Std.HashMap String Int64)
  "[{}].filter(i, i == this && [i] == dyn([{}])) == []" []
pv_cel compDemand (Array Int64)
  "[[]].filter(i, i == this && [0].map(j, i) == dyn([[1u]])) == []" []
pv_cel filterDemand (Array Int64)
  "[[]].filter(i, i == this && [i].filter(j, true) == dyn([[1u]])) == []" []
pv_cel selectedDemand (Array Int64)
  "[[]].filter(i, i == this && {'a': i}.a == dyn([1u])) == []" []
pv_cel indexedDemand (Array Int64)
  "[[]].filter(i, i == this && [i][0] == dyn([1u])) == []" []
pv_cel mixedDemandMatch (Array Int64)
  "[[]].filter(i, i == this && [i] == dyn([[]])) == []" []
pv_cel siblingList (Array Int64)
  "[[]].filter(i, i == this && [[], i] == dyn([[], [1u]])) == []" []
pv_cel siblingMap (Array Int64)
  "[[]].filter(i, i == this && {'a': [], 'b': i} == dyn({'a': [1u], 'b': [2u]})) == []" []
pv_cel siblingBranch (Array Int64)
  "[[]].filter(i, i == this && (false ? [] : i) == dyn([1u])) == []" []
pv_cel siblingConcat (Array Int64)
  "[[]].filter(i, i == this && (i + []) == dyn([1u])) == []" []
pv_cel nestedDemand (Array Int64)
  "[[]].filter(i, i == this && [i].map(k, [k]) == dyn([[[1u]]])) == []" []
pv_cel siblingMapResult (Array Int64)
  "[[[]].map(i, i == this, i)[0], [].map(j, j)] == dyn([[1u], [2u]])" []
pv_cel siblingFilter (Array Int64)
  "[[]].filter(i, i == this && [i, [].filter(k, k == dyn(1u))] == dyn([[1u], [2u]])) == []" []
pv_cel filteredValue (Array Int64)
  "[[]].filter(i, i == this && {'x': [i].filter(j, j == this)} == dyn({'x': [[1u]]})) == []" []
pv_cel conditionalValue (Array Int64)
  "[[]].filter(i, i == this && (i == [] ? [] : i) == dyn([1u])) == []" []
-- A double lookup on an empty map still needs a legal storage key.
pv_cel emptyDouble (Float) "this == 0.0 || {}[dyn(this)] == 'x'" []
pv_cel emptyDoubleFraction (Float) "this == 1.5 || {}[dyn(this)] == 'x'" []
pv_cel emptyDoubleIntegral (Float) "this == 1.0 || {}[dyn(this)] == 'x'" []
pv_cel emptyDoubleRight (Float) "{}[dyn(this)] == 'x' || this == 1.5" []
pv_cel floatKey (Float32)
  "this == 1.5 || dyn({})[dyn(this)] == 'x'" []
-- An enclosing collection or conditional fixes one carrier for all
-- sibling comprehensions, before their own numeric comparisons supply hints.
pv_cel siblingFilters (Int64)
  "[[].filter(i, i == this), [].filter(j, j == dyn(1u))].size() == 2" []
pv_cel siblingFiltersRev (Int64)
  "[[].filter(j, j == dyn(1u)), [].filter(i, i == this)].size() == 2" []
pv_cel siblingValues (Int64)
  "{'a': [].filter(i, i == this), 'b': [].filter(j, j == dyn(1u))}.size() == 2" []
pv_cel siblingValuesRev (Int64)
  "{'b': [].filter(j, j == dyn(1u)), 'a': [].filter(i, i == this)}.size() == 2" []
pv_cel siblingArms (Int64)
  "(this > 0 ? [].filter(i, i == this) : [].filter(j, j == dyn(1u))).size() == 0" []
pv_cel siblingArmsRev (Int64)
  "(this > 0 ? [].filter(j, j == dyn(1u)) : [].filter(i, i == this)).size() == 0" []
pv_cel siblingTransforms (Int64)
  "[[].map(i, i == this, i), [].map(j, j == dyn(1u), j)].size() == 2" []
pv_cel nestedSiblings (Int64)
  "[[[].filter(i, i == this)], [[].filter(j, j == dyn(1u))]].size() == 2" []
pv_cel siblingAppend (Int64)
  "([].filter(i, i == this) + [].filter(j, j == dyn(1u))) == []" []
-- A floating comparison or query may constrain an empty map. Its actual
-- storage still requires an integer key, including under a traversal.
pv_cel allDoubleKeys (Float) "{}.all(k, k == dyn(this))" []
pv_cel existsDoubleKeys (Float) "{}.exists(k, k == dyn(this))" []
pv_cel oneDoubleKeys (Float) "{}.exists_one(k, k == dyn(this))" []
pv_cel filterDoubleKeys (Float) "{}.filter(k, k == dyn(this)).size() == 0" []
pv_cel mapDoubleKeys (Float) "{}.map(k, k == dyn(this)).size() == 0" []
pv_cel inDynDoubleKeys (Float) "dyn(this) in {}" []
pv_cel inDoubleKeys (Float) "this in {}" []
pv_cel allFloatKeys (Float32) "{}.all(k, k == dyn(this))" []
pv_cel existsFloatKeys (Float32) "{}.exists(k, k == dyn(this))" []
pv_cel oneFloatKeys (Float32) "{}.exists_one(k, k == dyn(this))" []
pv_cel filterFloatKeys (Float32) "{}.filter(k, k == dyn(this)).size() == 0" []
pv_cel mapFloatKeys (Float32) "{}.map(k, k == dyn(this)).size() == 0" []
pv_cel inDynFloatKeys (Float32) "dyn(this) in {}" []
pv_cel inFloatKeys (Float32) "this in {}" []
pv_cel filteredKeys (Float) "{}.map(k, k == dyn(this), k).size() == 0" []
pv_cel dynKeys (Float32) "dyn(dyn({})).filter(k, k == dyn(this)).size() == 0" []
pv_cel branchKeys (Float) "(this == 1.5 ? {} : {}).map(k, k == dyn(this)).size() == 0" []
pv_cel keySequence (Float)
  "[{}.filter(k, k == dyn(this)), [].filter(i, i == dyn(this))].size() == 2" []
pv_cel keySequenceRev (Float32)
  "[[].filter(i, i == dyn(this)), {}.filter(k, k == dyn(this))].size() == 2" []
-- Include nonempty outer traversals and retain failures in the receiver.
pv_cel nestedKeyUse (Float) "{}.all(k, k == dyn(this) && k in {})" []
pv_cel keyAsEntry (Float) "{}.map(k, {k: k == dyn(this)}).size() == 0" []
pv_cel rigidKeys (Float) "[{}.filter(k, k == dyn(this)), [this]].size() == 2" []
pv_cel rigidKeysRev (Float32) "[[this], {}.filter(k, k == dyn(this))].size() == 2" []
pv_cel disjointSiblings (Float) "[[].filter(i, i == this), [].filter(j, j == 'x')].size() == 2" []
pv_cel mixedKeyUse (Float) "{}.exists(k, k == dyn(this) && k == 'x')" []
pv_cel iteratedArms (Int64)
  "[(this == 0 ? [] : []).filter(i, i == this), (this > 0 ? [] : []).filter(j, j == dyn(1u))].size() == 2" []
pv_cel fallibleEmpty (Float) "(1 / 0 == 0 ? {} : {}).filter(k, k == dyn(this)).size() == 0" []
pv_cel rigidArms (Float) "[(this == 1.5 ? {} : {}).filter(k, k == dyn(this)), [this]].size() == 2" []
pv_cel deepDoubleKey (Float) "[{}].all(m, m.all(k, k == dyn(this)))" []
pv_cel deepNested (Float)
  "[[{}].filter(i, i.all(k, k == dyn(this))), [{}].filter(j, j.all(k, k == dyn(1u)))].size() == 2" []
-- A missing item in a selected branch is an error only if evaluated.
pv_cel indexedArm (Int64) "this == (this > 0 ? [][0] : this)" []
pv_cel selectedKey (Int64) "(this > 0 ? this : {}.k) == this" []
pv_cel indexedTransform (Int64) "this == (false ? [].map(i, i)[0] : this)" []
pv_cel indexedSibling (Int64)
  "[[].filter(i, i == this), (false ? [][0] : [].filter(j, j == dyn(1u)))].size() == 2" []
pv_cel quantifierOnSelectedMap (Float32) "{'a': {}, 'b': {}}.a.all(k, k == dyn(this))" []
pv_cel emptyMapArray (Float32) "this == 1.5 || [{}][0][dyn(this)] == 0" []
pv_cel bothMatches (String) "matches(this, '^a') && this.matches('c$')" []
pv_cel bothSizes (String) "size(this) == 2 && this.size() == 2" []
-- The common source carrier is required even when the immediate branches
-- have the same nominal type and the null is hidden under dyn.
pv_cel nestedNull (String)
  "(this != '' ? (this == 'x' ? dyn(null) : this) : this) == null" []
pv_cel nestedDynNull (String)
  "dyn(dyn((this != '' ? (this == 'x' ? dyn(null) : this) : this))) != null" []
pv_cel nullableRight (String)
  "null == dyn(this == '' ? this : dyn(this == 'x' ? this : null))" []
pv_cel nullableBoth (String)
  "dyn(this == '' ? (this == 'y' ? null : this) : (this == 'x' ? this : null)) != null" []
pv_cel byName (Array String) "this == {'k': []}.k" []
pv_cel byNameLeft (Array String) "{'k': []}.k == this" []
pv_cel nestedSelect (Array String) "this == dyn({'a': {'b': [[]]}}.a).b[0]" []
pv_cel nestedSelectLeft (Array String) "{'a': {'b': [[]]}}.a.b[0] == this" []
pv_cel directEmptyMap (Std.HashMap String Int64) "this in [{}]" []
pv_cel wrappedEmptyMap (Std.HashMap String Int64) "this in dyn([{}])" []
pv_cel nestedEmptyMap (Std.HashMap String Int64) "this in dyn(dyn([{}]))" []
pv_cel selectedEmptyMap (Std.HashMap String Int64) "this in dyn(this.size() > 0 ? [] : ([{}]))" []
pv_cel containsSignedExpr (Array Int32) "this.contains(1 + 1)" []
pv_cel containsUnsignedExpr (Array UInt32) "this.contains(1u + 1u)" []
pv_cel containsSingleExpr (Array Float32) "this.contains(1.0 + 1.0)" []
pv_cel mixedContains (Array Int64) "this.contains(1u)" []
pv_cel nestedContains (Int64) "[[1]].contains([1u])" []
pv_cel emptyContains (Int64) "[[]].contains([])" []
pv_cel mapContains (Array (Std.HashMap String Int64)) "this.contains({'k':1u})" []
pv_cel nestedMapContains (Int64) "[{'k':[1]}].contains({'k':[1u]})" []
pv_cel bothEmpty (Int64) "[{}] == [{}] && [] == []" []
pv_cel negatedList (UInt64) "[!(1u / this == 1u)].size() == 1" []
pv_cel negatedMap (Array Int64) "this.map(n, !(1 / n == 1)).size() == 1" []
pv_cel negatedSelection (Array Int64) "this.map(n, n != 0, !(1 / n == 1)).size() == 1" []
pv_cel filteredMap (Int64) "[true].map(i, 10 / this > 0 ? true : false, !i).exists(j, !j)" []
pv_cel mappedIndex (Int64) "[true].map(i, 10 / this > 0 ? true : false)[0]" []
pv_cel mappedMember (Int64) "true in [true].map(i, 10 / this > 0 ? true : false)" []
pv_cel filteredEq (Int64) "[true].filter(i, 10 / this > 0 ? true : false) == [true]" []
pv_cel joined (Int64) "([true].map(i, 10 / this > 0 ? true : false) + [false]).exists(j, j)" []
pv_cel chooseList (Int64) "(this < 0 ? [] : [true].filter(i, 10 / this > 0 ? true : false)).size() > 0" []
pv_cel nestedMapped (Int64) "[[true].map(i, 10 / this > 0 ? true : false)].all(j, j[0])" []
pv_cel mappedOne (Int64) "[true].map(i, 10 / this > 0 ? true : false).exists_one(j, j)" []
pv_cel sameMap (Std.HashMap String Int64) "this == {'a': 1}" []
pv_cel nestedMaps (Int64)
  "['other'].all(k, {'a': {'fixed': 1}, 'b': {'f': 2}} == dyn({'b': {'f': 2u}, 'a': {k: 1u}}))" []

-- Identity conversions preserve the observed time and require no parser.
pv_cel timestampIdentity (Cel.Timestamp) "timestamp(dyn(this)) == this" []
pv_cel durationIdentity (Cel.Duration) "duration(this) == this" []

-- Map membership converts the floating-point query to an integer before
-- searching. A list uses ordinary mixed CEL equality on the same values.
section
open Cel.Source Cel.Source.Compiler

private def query : Value := .double 0x4340000000000000  -- 2^53

example : booleanResult (membership default query
      (.map [(.signed 9007199254740993, .null)])) =
    .value false := by decide +kernel

example : booleanResult (membership default query
      (.map [(.signed 9007199254740992, .null)])) =
    .value true := by decide +kernel

example : booleanResult (membership default query
      (.list [.signed 9007199254740993])) =
    .value true := by
  simp only [Cel.Source.membership, List.anyM_cons, List.anyM_nil]
  decide +kernel

example (n : Primitives.Native) (m : Std.HashMap Int64 Int32) (x : Float) :
    RepresentsValue (some ((m.toList.map Prod.fst).any fun k =>
      Cel.Numeric.doubleKeyEqual x (Cel.Numeric.ofInt64 k)))
      (Cel.Source.membership n (reflect x) (reflect m)) :=
  double_membership_represents n x m

end

example (n : Cel.Source.Primitives.Native) (xs : Array Int64) :
    ((∀ i ∈ xs, i > 0) ↔ (∃ j ∈ xs, j > 0)) ↔ Cel.Source.accepts
      (Cel.Source.eval n agree.depth (Cel.Source.Environment.forValue n (Cel.Source.reflect xs))
        agree.expression) :=
  agree_preserves (native := n) (value := xs)

-- These are native projections. No source model or type conversion is
-- required of a caller using a generated refinement.
example (b : Capture) (h : Valid.Capture.ValidPred b) :
    ∀ n ∈ b.nums, if e : (b.nums[(0 : Nat)]?).isSome then n ≤ (b.nums[(0 : Nat)]?).get e else False :=
  h.nums
example (b : Valid.Names) : Valid.Names.decodeD_1 b.decode ≠ 1 := b.choice_Type_1
example (b : Valid.Names) : Valid.Names.decodeD_1 b.decode ≠ 2 := b.Child_1
example (b : Valid.Names) : Valid.Names.decodeD_1 b.decode ≠ 3 := b.Status_1
example (b : Valid.Names) : Valid.Names.decodeD_1 b.decode ≠ 4 := b.decodeD_2
example (b : Valid.Names) : b.choice.isSome ∨ Valid.Names.decodeD_1 b.decode ≠ 5 := b._sizeOf_1_1
example (x : Valid.Witness.schemaBackend) : x.n.val > 0 := x.n.property
example (x : Valid.Witness.schemaLookups) : x.n.val > 0 := x.n.property
example (x : Valid.Witness.schema_verified) : x.n.val > 0 := x.n.property
example (x : Valid.Witness) :
    (if x.child.isSome then (Valid.Witness.childD x.child).n else 0) < 10 := x.ValidPred_1_1
example (time : Cel.Timestamp) (x : Witness) :
    Valid.Witness.ValidPred x ↔ Valid.Witness.schema_1.schemaRules.Accepts
      (Valid.Witness.schema_1.schemaBackend time) (Valid.Witness.schema_1.schemaValue x) :=
  Valid.Witness.schema_1.schema_verified time x
example (b : Scoped) (h : Valid.Scoped.ValidPred b) :
    ∀ row ∈ b.rows, row.label ≠ "" := h.labeled
example (b : Valid.Scoped) : ∀ row ∈ b.rows, row.label ≠ "" := b.labeled
example (b : RepeatedLimit) (h : Valid.RepeatedLimit.ValidPred b) :
    ∀ child ∈ b.children, Valid.Capture.ValidPred child := h.children_elems
example (b : Valid.ItemLimit) : ∀ n ∈ b.numbers.val, n > 0 ∧ n < 20 := b.numbers.property.1
example (b : Valid.ItemLimit) : ∀ v ∈ b.keyed.val.values, v > 0 ∧ v < 10 := b.keyed.property.2.1
example (b : Valid.Example) : b.other.getD "" ≠ "bad" := b.fallback
example : Valid.Example.defaultD none = "" := rfl
example (b : Valid.Contains) :
    Cel.containsBy (· == ·) (1 : Int64) b.nums.val.toList := b.nums.property
example (p : pb64.authz.v1.Valid.Principal) (q : Request) (h : Valid.Policy.AccessPolicy p q) :
    q.user_id = p.toBase.id := h.owner
example (n : Cel.Source.Primitives.Native) (xs : Array Int64) :
    Cel.containsBy (· == ·) (1 : Int64) xs.toList ↔ Cel.Source.accepts
      (Cel.Source.eval n 2 (Cel.Source.Environment.forValue n (Cel.Source.reflect xs))
        (.call "contains" (some (.ident "this")) [.literal (.signed 1)])) :=
  Valid.Contains.schemaCel1_0_preserves (native := n) (value := xs)
example (a : Valid.Arrays) : ∀ n ∈ a.inputs.val, n > 0 := a.inputs.property
example (a : Valid.Arrays) : a.codes.val.map UInt32.toUInt64 = #[1, 4294967295] := a.arrays
example (p : Valid.Presence) : p.single.toBits ≠ 0 := by simpa using p.single_1
example (p : Valid.Presence) : p.reading.toBits ≠ 0 := by simpa using p.reading_1

-- Check both the input name and the type of a binder-sensitive certificate.
example (n : Cel.Source.Primitives.Native) (xs : Array UInt64) :
    (∀ value ∈ xs, value > 0) ↔ Cel.Source.accepts (Cel.Source.eval n Valid.Arrays.schemaCel1_0.depth
      (Cel.Source.Environment.forValue n (Cel.Source.reflect xs)) Valid.Arrays.schemaCel1_0.expression) :=
  Valid.Arrays.schemaCel1_0_preserves (native := n) (value := xs)

example (time : Cel.Timestamp) (b : Defaults) :
    Valid.Defaults.ValidPred b ↔ Valid.Defaults.schemaRules.Accepts
      (Valid.Defaults.schemaBackend time) (Valid.Defaults.schemaValue b) :=
  Valid.Defaults.schema_verified time b

-- A missing receiver cannot become present by reading its default value.
example (x : CollectedPresence) :
    Valid.CollectedPresence.ValidPred x ↔ x.imported.isSome := by
  rcases x with ⟨_ | parent, box, _⟩
  · exact ⟨fun h => h.legacy_indexed, fun h => by cases h⟩
  refine ⟨fun _ => rfl, fun _ => ⟨by simp, by simp, by simp [Cel.boolEq], rfl, ?_, by simp, rfl⟩⟩
  rcases box with _ | ⟨_ | child, _⟩ <;> rfl

-- Constructors, accessors, getters and proof fields share their respective namespaces.
example (m : Valid.M) : Valid.M.field_schemaYD_1 m.field_schemaY ≠ 2 := m.field_schemaYD_1_1
example (m : Valid.M) : Valid.M.choice_Type.field_schema_or_default_1 m.choice ≠ 5 := m.arm
example (n : Int64) : Valid.M.choice_Type.field_schema_or_default_1 (some (.field_schema n)) = n := rfl
example (n : Int64) : Valid.M.second_Type.field_schemaX_or_default_2 (some (.field_schemaX n)) = n := rfl

private def check (result : Except Protovalidate.Violation α) (id := "") : IO Unit :=
  match result with
  | .ok _ => unless id.isEmpty do throw (IO.userError s!"expected {id}")
  | .error e => unless !id.isEmpty && e.ruleId == id do throw (IO.userError s!"expected {id}, got {e}")

public def main : IO Unit := do
  -- Explicit presence distinguishes an absent proto2 scalar from its default.
  let zero : legacy.v1.Legacy := {n := some 0, s := some "", b := some false, ratio := some 0, req := 0}
  let validate := fun x => Valid.ImportedPresence.validate {imported := some x}
  check (Valid.ImportedPresence.validate {}) "legacy.req"
  for box in [none, some ({} : CollectedPresence.Box), some {imported := some zero}] do
    check (Valid.CollectedPresence.validate {box}) "legacy.indexed"
    check (Valid.CollectedPresence.validate {box, imported := some zero})
    check (Valid.CollectedPresence.validate {box, imported := some {zero with req := 1}})
  check (validate zero)
  check (validate {zero with req := 1})
  check (validate {zero with n := none}) "legacy.n"
  check (validate {zero with n := some (-1)}) "legacy.n"
  check (validate {zero with s := none}) "legacy.s"
  check (validate {zero with s := some "bad"}) "legacy.s"
  check (validate {zero with b := none}) "legacy.b"
  check (validate {zero with b := some true}) "legacy.b"
  check (validate {n := some 1, s := some "ok", b := some true, ratio := some 1})
  check (validate {zero with detail := some {}}) "legacy.detail"
  check (validate {zero with detail := some {code := some (-1)}}) "legacy.detail"
  check (validate {zero with detail := some {code := some 0}})
  check (validate {zero with ratio := none}) "legacy.ratio"
  check (validate {zero with ratio := some (-1)}) "legacy.ratio"
  check (validate {zero with detail := some {code := some 0, readings := #[0]}})
  check (validate {zero with detail := some {code := some 0, readings := #[-1]}}) "legacy.readings"
  check (Valid.DescriptorSpan.validate {}) "span.start"
  check (Valid.DescriptorSpan.validate {span := some {}}) "span.start"
  check (Valid.DescriptorSpan.validate {span := some {start := some (-1)}}) "span.start"
  check (Valid.DescriptorSpan.validate {span := some {start := some 0}})
  check (Valid.DescriptorSpan.validate {span := some {start := some 1}})
  for tag in [none, some Tag.label] do
    check (Valid.ArmCollision.validate {tag}) "label.check"
    check (Valid.ArmCollision.validate {tag, choice := some (.label "")})
    check (Valid.ArmCollision.validate {tag, choice := some (.label "ok")})
    check (Valid.ArmCollision.validate {tag, choice := some (.label "bad")}) "label.check"
  let paired : ReservedGroups := { decoder_rep_packed := some (.n 1), «end» := some (.encode_ "ok") }
  check (Valid.ReservedGroups.validate {})
  check (Valid.ReservedGroups.validate paired)
  check (Valid.ReservedGroups.validate {paired with decoder_rep_packed := some (.n 0)}) "int64.gt"
  check (Valid.ReservedGroups.validate {paired with «end» := some (.encode_ "")}) "string.min_len"
  check (Valid.ReservedGroups.validate {paired with «end» := some (.encode_ "bad")}) "paired"
  check (Valid.ReservedGroups.validate {paired with «end» := some (.«from» 2)}) "paired"
  check (Valid.M.validate {})
  check (Valid.M.validate {choice := some (.schema_or_default 0)}) "int64.gt"
  check (Valid.M.validate {choice := some (.field_schema 5)}) "arm"
  check (Valid.M.validate {second := some (.schemaX_or_default 0)}) "int64.gt"
  check (Valid.M.validate {field_schemaY := some 2}) "field_schemaYD_1"
  let .ok m := Valid.M.validate {choice := some (.field_schema 3), second := some (.field_schemaX 4)}
    | throw (IO.userError "expected a validated choice")
  unless Valid.M.choice_Type.field_schema_or_default_1 m.choice == 3 &&
      Valid.M.second_Type.field_schemaX_or_default_2 m.second == 4 &&
      Valid.M.choice_Type.schema_or_default_or_default m.choice == 0 do
    throw (IO.userError "wrong oneof accessor")
  check (Valid.Box.validate {})
  check (Valid.Box.validate {child := some {}, other := some {n := 1}})
  check (Valid.Box.validate {child := some {n := 1}}) "zero"
  check (Valid.Box.validate {child := some {}, other := some {n := 2}}) "keyed"
  check (Valid.Box.validate {other := some {n := 1}}) "selected"
  check (Valid.Carriers.validate {})
  check (Valid.Carriers.validate {d := some {}, t := some {}, methods := some {fromInt32 := 1}})
  check (Valid.Carriers.validate {d := some {n := 1}}) "period"
  check (Valid.Carriers.validate {t := some {n := 1}}) "clock"
  check (Valid.Carriers.validate {methods := some {toInt32 := 1}}) "methods_ok"
  check (Valid.Carriers.validate {methods := some {fromInt32 := -1}}) "methods_ok"
  check (Valid.Nullable.validate {}) "equals_null"
  check (Valid.Nullable.validate {items := some {}}) "equals_null"
  check (Valid.Nullable.validate {request := some {child := some {}}}) "equals_null"
  check (Valid.Nullable.validate {items := some {}, request := some {}})
  check (Valid.Nullable.validate {items := some {}, request := some {child := some {}}}) "not_null"
  check (Valid.Capture.validate {})
  check (Valid.Capture.validate {nums := #[4,1,4], choice := some (.number 0)})
  check (Valid.Capture.validate {nums := #[1,2]}) "this.all(b, b <= this[0])"
  check (Valid.Names.validate {choice := some (.number 1), detail := some (.child {text := "ok"})})
  check (Valid.Names.validate {detail := some (.child {})}) "string.min_len"
  for (n,id) in [(1,"choice_Type"), (2,"Child"), (3,"Status"), (4,"decodeD"), (5,"_sizeOf_1")] do
    check (Valid.Names.validate {decode_ := some n}) id
  check (Valid.Names.validate {choice := some (.number 1), decode_ := some 5})
  let valid : Witness := {
    child := some {n := 1}, table := some {n := 2}, checked := some {n := 3}, extra := some {n := 4} }
  check (Valid.Witness.validate valid)
  check (Valid.Witness.validate {child := some {n := 10}}) "ValidPred_1"
  for bad in [{child := some {}}, {table := some {}}, {checked := some {}}, {extra := some {}}] do
    check (Valid.Witness.validate bad) "int64.gt"
    check (Valid.Collected.validate {records := #[bad]}) "int64.gt"
    check (Valid.Collected.validate {choice := some (.selected bad)}) "int64.gt"
  check (Valid.Collected.validate {records := #[valid], choice := some (.selected valid)})
  check (Valid.Collected.validate {records := #[valid,valid,valid]}) "repeated.max_items"
  -- The absent child reads as the default object. Explicit zero still has presence.
  check (Valid.Collected.validate {})
  check (Valid.Collected.validate {request := some {child := some {}}, rows := #[{}]})
  check (Valid.Collected.validate {items := some {}, request := some {child := some {optional_a := some 1}}})
  check (Valid.Collected.validate {items := some {optional_a := some 1}}) "single"
  check (Valid.Collected.validate {request := some {child := some {optional_a := some 1}}}) "single"
  check (Valid.Collected.validate {request := some {child := some {optional_a := some 0}}}) "mixed"
  check (Valid.Collected.validate {items := some {name := some "blocked"}}) "nested"
  check (Valid.Collected.validate {items := some {optional_b := some 0}}) "keyed"
  check (Valid.Collected.validate {choice := some (.selected {child := some {n := 8}})}) "branch"
  check (Valid.Collected.validate {rows := #[{optional_a := some 1}]}) "actual"
  check (Valid.ManyChoices.validate {})
  let choices : ManyChoices := {
    choice1 := some (.number1 1), choice2 := some (.label2 "a"), choice3 := some (.number3 1)
    choice4 := some (.label4 "b"), choice5 := some (.number5 1), choice6 := some (.label6 "c")
    choice7 := some (.number7 1), choice8 := some (.label8 "d"), choice9 := some (.number9 1)
    choice10 := some (.label10 "e"), choice11 := some (.number11 1), choice12 := some (.label12 "f") }
  check (Valid.ManyChoices.validate choices)
  check (Valid.ManyChoices.validate {choices with choice1 := some (.number1 0)}) "int64.gt"
  check (Valid.ManyChoices.validate {choices with choice12 := some (.label12 "")}) "string.min_len"
  check (Valid.Scoped.validate {choice := some (.label ""), rows := #[{label := "ok"}]})
  check (Valid.Scoped.validate {choice := some (.label "ok"), rows := #[{}]}) "labeled"
  check (Valid.Scoped.validate {rows := #[{label := "ok"},{}]}) "labeled"
  check (Valid.Scoped.validate {choice := some (.label "blocked"), rows := #[{label := "ok"}]}) "parent"
  check (Valid.MapKeys.validate {keys := #["fixed"]})
  check (Valid.MapKeys.validate {keys := #["other"]}) "keys"
  check (Valid.RepeatedLimit.validate {children := #[{}]})
  check (Valid.RepeatedLimit.validate {children := #[{},{}]}) "this.size() != 2"
  check (Valid.RepeatedLimit.validate {children := #[{nums := #[1,2]}]}) "this.all(b, b <= this[0])"
  check (Valid.ItemLimit.validate {numbers := #[1], keyed := .ofList [("key",9)]})
  check (Valid.ItemLimit.validate {numbers := #[20]}) "repeated.items"
  check (Valid.ItemLimit.validate {numbers := #[1,2]}) "this.size() != 2"
  check (Valid.ItemLimit.validate {keyed := .ofList [("bad",1)]}) "map.keys"
  check (Valid.ItemLimit.validate {keyed := .ofList [("key",10)]}) "map.values"
  check (Valid.ItemLimit.validate {keyed := .ofList [("k60",1)]}) "!('k60' in this)"
  check (Valid.Example.validate {})
  check (Valid.Example.validate {default := some ""}) "string.min_len"
  check (Valid.Example.validate {default := some "ok", other := some "bad"}) "fallback"
  check (Valid.Example.validate {some := some "ok", none := some "ok", id := "a", map := "b"}) "names"
  let contains : Contains := {nums := #[0,1], codes := #[2], labels := #["ok"]}
  check (Valid.Contains.validate contains)
  check (Valid.Contains.validate {contains with nums := #[0]}) "this.contains(1)"
  check (Valid.Contains.validate {contains with codes := #[1]}) "this.contains(2)"
  check (Valid.Contains.validate {contains with labels := #["bad"]}) "this.contains('ok')"
  check (Valid.Branches.validate {divisor := 2, quantified := some 2})
  for x in [0,-1] do
    check (Valid.Branches.validate {divisor := 2, quantified := some x}) "quantified"
  check (Valid.Branches.validate {divisor := 2})
  check (Valid.Branches.validate {divisor := -1})
  for divisor in [0,3,-2] do
    check (Valid.Branches.validate {divisor}) "branch"
  check (Valid.Branches.validate {divisor := 2, nested := .ofList [("k64", {})]})
  check (Valid.Branches.validate {divisor := 2, nested := .ofList [("k63", {nums := #[0,1]})]})
    "!('k63' in this)"
  check (Valid.Branches.validate {divisor := 2, nested := .ofList [("bad", {nums := #[0,1]})]})
    "map.values.message"
  check (Valid.Branches.validate {divisor := 2, terms := #[1]})
  check (Valid.Branches.validate {divisor := 2, terms := #[0]}) "mapped"
  check (Valid.Branches.validate {divisor := 2, terms := #[1,2]}) "filtered"
  check (Valid.Traversal.validate {mapped := some 2, filtered := some 2})
  check (Valid.Traversal.validate {mapped := some (-1)}) "mapped"
  check (Valid.Traversal.validate {mapped := some 0}) "mapped"
  -- Filtering out the singleton makes all true. A failed filter still fails validation.
  check (Valid.Traversal.validate {filtered := some (-1)})
  check (Valid.Traversal.validate {filtered := some 0}) "filtered"
  let .ok reader := pb64.authz.v1.Valid.Principal.validate {id := 7, roles := #["reader"]}
    | throw (IO.userError "invalid reader")
  let .ok other := pb64.authz.v1.Valid.Principal.validate {id := 7}
    | throw (IO.userError "invalid principal")
  check (Valid.Policy.AccessValidatePolicy reader {user_id := 7})
  check (Valid.Policy.RejectValidatePolicy reader {user_id := 7}) "other"
  check (Valid.Policy.AccessValidatePolicy reader {user_id := 8}) "owner"
  check (Valid.Policy.AccessValidatePolicy other {user_id := 7}) "reader"
  let a : Arrays := {inputs := #[3, 4], codes := #[1, 4294967295]}
  check (Valid.Arrays.validate a)
  check (Valid.Arrays.validate {a with inputs := #[0]}) "this.all(value, value > 0u)"
  check (Valid.Arrays.validate {a with codes := #[1, 0]}) "codes"
  check (Valid.Containers.validate {})
  check (Valid.Containers.validate {items := #[{}]}) "compatible"
  let t : Table := {rows := #[{}], values := #[{}]}
  check (Valid.Table.validate t)
  check (Valid.Table.validate {rows := #[{count := -1}], values := #[{count := 4294967295}]})
  check (Valid.Table.validate {}) "signed"
  check (Valid.Table.validate {t with values := #[]}) "unsigned"
  check (Valid.Defaults.validate {})
  for id in [0,1] do
    for child in [none,some ({} : Item)] do
      let request : Request := {user_id := id, child}
      check (Valid.Defaults.validate {request := some request})
      check (Valid.Defaults.validate {
        request := some request
        items := some {name := some "amy", optional_b := some 0}})
  let wrong : Request := {child := some {optional_a := some 5, name := some "blocked"}}
  check (Valid.Defaults.validate {request := some wrong}) "selected"
  check (Valid.Defaults.validate {request := some {child := some {optional_a := some 0}}}) "selected_presence"
  check (Valid.Defaults.validate {request := some {child := some {name := some "blocked"}}}) "nested"
  check (Valid.Defaults.validate {request := some {child := some {score := 1}}}) "score"
  check (Valid.Defaults.validate {items := some {name := some "amy", optional_b := some 0, score := 1}}) "score"
  check (Valid.Defaults.validate {
    request := some wrong, items := some {name := some "amy", optional_b := some 0}})
  check (Valid.Defaults.validate {items := some {}})
    "this.name.startsWith('a') && this.optional_a == this.optional_b && !has(this.optional_a) && has(this.optional_b)"
  let p : Presence := {ignored := #[{}], single := 1, reading := 1}
  check (Valid.Presence.validate p)
  check (Valid.Presence.validate {p with explicit_zero := some 0}) "uint32.gt"
  check (Valid.Presence.validate {p with single := 0}) "single"
  check (Valid.Presence.validate {p with reading := 0}) "reading"
  check (Valid.Presence.validate {p with
    single := Float32.ofBits 0x80000000,
    reading := Float.ofBits 0x8000000000000000})
  check (Valid.Presence.validate {p with
    single := Float32.ofBits 0x7fc00001,
    reading := Float.ofBits 0xfff8000000000042})
  check (Valid.Bounds.validate {link := some ""}) "string.uri_empty"
  check (Valid.Bounds.validate {link := some "bad"}) "string.uri"
  check (Valid.Bounds.validate {
    data := some ⟨#[0,97,255]⟩
    exact := some 0.5
    point := some (Cel.Timestamp.mk 123 4)
    delay := some (Cel.Duration.mk 0 (-3))
    token := some ⟨#[0,255]⟩
    finite := some (Float32.ofBits 1)
    price := some (-0.15625)
    period := some (Cel.Duration.mk (-13) (-9))})
  check (Valid.Bounds.validate {token := some ⟨#[97]⟩}) "bytes.not_in"
  check (Valid.Bounds.validate {token := some ⟨#[98]⟩}) "bytes.in"
  for bits in [0x7f800000, 0xff800000, 0x7fc00001] do
    check (Valid.Bounds.validate {finite := some (Float32.ofBits bits)}) "float.finite"
  check (Valid.Bounds.validate {samples := #[Float32.ofBits 0x7f800000]})
  for bits in [0xff800000, 0x7fc00001] do
    check (Valid.Bounds.validate {samples := #[Float32.ofBits bits]}) "samples"
  check (Valid.Bounds.validate {price := some 0.15625}) "double.const"
  check (Valid.Bounds.validate {period := some (Cel.Duration.mk (-13) (-8))}) "duration.const"
  check (Valid.Bounds.validate {data := some ⟨#[0,255]⟩}) "bytes.contains"
  check (Valid.Bounds.validate {exact := some (Float.ofBits 0x3fe0000000000001)}) "double.gte_lte"
  check (Valid.Bounds.validate {point := some (Cel.Timestamp.mk 123 5)}) "timestamp.gte_lte"
  check (Valid.Bounds.validate {delay := some (Cel.Duration.mk 0 2)}) "duration.gt_lt_exclusive"
