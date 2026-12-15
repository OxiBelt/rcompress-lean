import RCompress.Algorithms.Waves.SetupListSchedule

open RCompress LZ LZ.Wave Shortcut.Bands.Setup Balance

namespace WLightStudy

def sequences : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (sequences n).flatMap fun tail => (List.range 5).map (·::tail)

def test (n : Nat) : IO Unit := do
  let mut digit := 0
  let mut scheduled := 0
  let mut both := 0
  let mut tight := 0
  let mut failures := 0
  for ws in sequences n do
    let best := (robust 3 5 (system ws)).peak
    let greedy := worst (system ws) 3 5 (balance ws)
    let second := (place ws).peak
    let chosen := worst (system ws) 3 5 (hybrid ws)
    unless chosen == min greedy second && best ≤ chosen && 2*second ≤ 3*best do
      throw <| IO.userError "hybrid"
    if greedy == best then digit := digit+1
    if second == best then scheduled := scheduled+1
    if chosen == best then both := both+1
    if best > 0 && 2*second == 3*best then tight := tight+1
    if chosen > best then failures := failures+1
  IO.println s!"{n},{5^n},{digit},{scheduled},{both},{tight},{failures}"

end WLightStudy

def main : IO Unit := do
  IO.println "length,systems,digits_optimal,list_optimal,hybrid_optimal,list_tight,hybrid_misses"
  for n in [:7] do WLightStudy.test n
