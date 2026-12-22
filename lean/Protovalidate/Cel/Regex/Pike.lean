module

public import Protovalidate.Cel.Regex.Meaning

@[expose] public section
namespace Cel.Regex

theorem search_correct (p : Prog) (entry : Nat) (input : String) :
    search p entry input = true ↔ ∃ i ≤ input.toList.length, Accept p input.toList entry i :=
  CommonUtils.Pattern.Regex.search_correct p entry input

end Cel.Regex
