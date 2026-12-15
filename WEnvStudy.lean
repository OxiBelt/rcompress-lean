import RCompress.Algorithms.Waves.StageEnvelope

open RCompress RCompress.LZ LZ.Wave
namespace WEnvStudy

def test (r n : Nat) : IO Unit := do
  let traces := Profile.profile Profile.total r (Profile.run n)
  let stop := Profile.budget r n
  let mut previous := n+1
  let mut biggest := 0
  let mut last := 0
  for s in [:stop+1] do
    let price := Uniform.lower r n s
    let best := ((traces.filter (fun pair => pair.2 ≤ s)).map Prod.fst).min?
    unless price < previous && best == some price do throw <| IO.userError "step"
    if s > 0 then biggest := max biggest (previous-price)
    last := previous-price
    previous := price
  unless previous == rounds (2^r) n do throw <| IO.userError "last"
  IO.println s!"{r},{n},{stop},{traces.length},{previous},{biggest},{if stop == 0 then 0 else last}"

end WEnvStudy

def main : IO Unit := do
  IO.println "r,length,stage_cutoff,points,issue_min,max_drop,last_drop"
  for r in [:6] do
    for n in [:41] do WEnvStudy.test r n
