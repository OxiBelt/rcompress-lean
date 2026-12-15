import RCompress.Algorithms.Waves.SetupApproximation

open RCompress LZ LZ.Wave Shortcut.Bands.Setup Balance

namespace WSpaceBoundStudy

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun ws => (List.range 5).map (·::ws)

def test (n : Nat) : IO Unit := do
  let mut count := 0
  let mut complete := 0
  let mut misses := 0
  let mut attainable := 0
  let mut probed := 0
  for ws in words n do
    let mut peak := 0
    for k in [:ws.sum+1] do
      let got := reached ws k
      if got > k then throw <| IO.userError "overshoot"
      peak := max peak (k-got)
      probed := probed+1
    unless peak == gap ws do throw <| IO.userError "sharp"
    let actual := worst (system ws) 3 5 (balance ws)
    let best := (robust 3 5 (system ws)).peak
    unless best ≤ actual && actual ≤ (ws.sum+1)/2+peak do throw <| IO.userError "cap"
    if peak == 0 then complete := complete+1
    if best < actual then misses := misses+1
    if actual == (ws.sum+1)/2+peak then attainable := attainable+1
    count := count+1
  IO.println s!"{n},{count},{probed},{complete},{misses},{attainable}"

end WSpaceBoundStudy

def main : IO Unit := do
  IO.println "length,systems,targets,complete,missed_optimum,hit_peak_bound"
  for n in [:6] do WSpaceBoundStudy.test n
