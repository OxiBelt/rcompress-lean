import RCompress.Algorithms.Waves.DoublingWork

open RCompress RCompress.LZ LZ.Wave
namespace WCostStudy

def run (n d : Nat) : IO Unit := do
  let xs := List.replicate n (Op.back d)
  let table := compile xs
  let depth := roundsFor n d
  let lanes := updates n depth
  let probes := lookups table depth
  let direct := (List.range depth).map (fun i => n-2^i*d)
  let mut dense := 0
  let mut edited := 0
  let mut actual := 0
  for r in [:depth+1] do
    let cells := staged table r
    unless cells == power table r && cells.length == n && (cells.take (2^r)).all ready do
      throw <| IO.userError "trim"
    if r < depth then
      let openCount := cells.countP active
      unless openCount == n-2^r*d do throw <| IO.userError "progress"
      actual := actual+openCount
      dense := dense+cells.length
      edited := edited+(cells.drop (2^r)).length
  unless dense == n*depth && probes == direct.sum && edited == lanes && probes == actual &&
      probes ≤ edited && edited ≤ dense && (d != 1 || probes == edited) do
    throw <| IO.userError "accounting"
  IO.println s!"{n},{d},{depth},{dense},{edited},{actual},{dense-edited},{edited-actual}"

end WCostStudy

def main : IO Unit := do
  IO.println "width,distance,stages,dense,trimmed,active,untouched,extra_terminal"
  for n in [0,1,2,3,4,7,8,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,258] do
    for d in [1,2,3,5,7,8,16,32,64,128,257] do WCostStudy.run n d
