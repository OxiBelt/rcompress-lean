import RCompress.Algorithms.Waves.RebaseFamily

open RCompress RCompress.LZ LZ.Wave

namespace WFamilyStudy

def test (d cap : Nat) : IO Unit := do
  let n := 24
  let ts := [Token.copy d n]
  let h := (List.range d).map UInt8.ofNat
  let expected := periodic h d n
  let mut ways := 1
  let mut probes := 0
  let mut largest := 0
  for i in [:n] do
    let choices := Rebase.choices cap d i
    ways := ways * choices.length
    for op in choices do
      let .back a := op | throw <| IO.userError "kind"
      let single := (program ts).set i op
      unless execute h single == some expected && a ≤ cap && a%d == 0 do
        throw <| IO.userError "lane"
      probes := probes+1
      largest := max largest a
  unless (ways > 0) == (Rebase.required ts ≤ cap) do throw <| IO.userError "feasibility"
  if ways > 0 then
    unless Rebase.demand (Shortcut.program cap ts) == largest do throw <| IO.userError "demand"
  IO.println s!"{d},{n},{cap},{ways},{probes},{largest}"

end WFamilyStudy

def main : IO Unit := do
  IO.println "distance,length,cap,programs,checked_lanes,greatest"
  for d in [1:13] do
    for cap in [0,1,2,3,4,5,7,8,11,16,24,32] do WFamilyStudy.test d cap
