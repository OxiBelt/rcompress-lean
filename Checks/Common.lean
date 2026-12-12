import RCompress

namespace Checks

def verify (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw <| IO.userError s!"failed {label}"

end Checks
