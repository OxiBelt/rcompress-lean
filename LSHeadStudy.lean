import RCompress.Formats.Brotli.Scalars.ScalarLead

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "byte,kind,shiftWidth,fermentWidth,agrees"
  for i in [:256] do
    let x := UInt8.ofNat i
    let kind := lead x
    let w := need x
    let f := Rewrite.ferment.unit x
    for p in [0,1,32767,32768,65535] do
      unless (Rewrite.shift p).unit x == w do throw <| IO.userError "unit"
    let ids := match kind with
      | .skip => 0
      | .one => 7
      | .two => 11
      | .three => 16
      | .four => 21
    IO.println s!"{i},{ids},{w},{f},{w == f}"
