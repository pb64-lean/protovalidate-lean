module

public import Protovalidate.Cel.Regex

@[expose] public section
namespace Cel.Regex

theorem Ranges.test_complement (rs : Ranges) (c : Char) :
    rs.complement.test c = !rs.test c :=
  CommonUtils.Pattern.Regex.Ranges.test_complement rs c

end Cel.Regex
