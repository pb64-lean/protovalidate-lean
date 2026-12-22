module

public import Protovalidate.Cel.Regex.Meaning

@[expose] public section
namespace Cel.Regex

theorem compileAst_correct (a : Ast) (w : List Char) (i : Nat) :
    Accept (compileAst a).1 w (compileAst a).2 i ↔ ∃ j, Matches w a i j :=
  CommonUtils.Pattern.Regex.compileAst_correct a w i

end Cel.Regex
