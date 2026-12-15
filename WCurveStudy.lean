import RCompress.Algorithms.Waves.HistorySpectrum

open RCompress LZ LZ.Wave Rebase.Uniform

namespace WCurveStudy

def test (w : Nat) : IO Unit := do
  let mut probes := 0
  let mut records := 0
  let mut plans := 0
  for d in [1,2,3,5,9] do
    for r in [:4] do
      let m : Mode := ⟨w,r⟩
      let h := (List.range d).map UInt8.ofNat
      let n := w*3+1
      let mut prior := n+1
      for c in [d:2*w+d] do
        let amount := price m d c n
        let xs := Shortcut.copy c d n
        let tasks := batches m (Shortcut.ceiling c d) n
        unless tasks.length == amount && perform [m] h xs tasks == some (periodic h d n) &&
            Local.Skip.estimate [m] (fun _ => 1) xs == some amount do
          throw <| IO.userError "capacity"
        if amount < prior then records := records+1
        if amount > prior then throw <| IO.userError "increasing"
        probes := probes+1
        prior := amount
        plans := plans+tasks.length
  let n := max 1 ((w-1)*w)
  let m : Mode := ⟨w,0⟩
  let prices := ((List.range' 1 w).map fun c => price m 1 c n)
  unless prices.eraseDups.length == w do throw <| IO.userError "spectrum"
  IO.println s!"{w},{probes},{records},{plans},{n},{prices.length}"

end WCurveStudy

def main : IO Unit := do
  IO.println "width,prices,records,issues_replayed,witness_length,distinct_witness_prices"
  for w in [1,2,3,4,6,8,12,16,24,32] do WCurveStudy.test w
