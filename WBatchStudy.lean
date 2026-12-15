import RCompress.Algorithms.Waves.HistorySpace

open RCompress LZ LZ.Wave Rebase.History

namespace WBatchStudy

def test (r id : Nat) (ts : List Token) : IO Unit := do
  let g := Profile.depth
  let menu := Profile.menu r
  let h := (List.range 64).map UInt8.ofNat
  let some out := decode ⟨256,1,258⟩ h ts | throw <| IO.userError "source"
  let s := scan g ts menu 256
  let actual := s.output.reverse
  let expected := frontier g ts menu 256
  unless actual.map Label.price == expected.map Label.price &&
    actual.map Label.tasks == expected.map Label.tasks do throw <| IO.userError "fusion"
  let k := s.calls
  let b := r+1
  unless k ≤ 2^r && s.peak ≤ 2*b && s.previous.length ≤ b && actual.length ≤ k*b &&
      s.pairs ≤ (k-1)*(b*b) do throw <| IO.userError "bounds"
  let mut taskCount := 0
  for x in actual do
    unless replay ts menu h x == some out do throw <| IO.userError "replay"
    taskCount := taskCount+x.tasks.length
  IO.println s!"{2^r},{id},{k},{s.peak},{s.pairs},{actual.length},{taskCount}"

end WBatchStudy

def main : IO Unit := do
  IO.println "width,case,rows,peak_adjacent,pair_bound,plans,tasks"
  let data : List (List Token) :=
    [[],[.lit 1],[.copy 1 64],[.copy 1 129],[.copy 2 23,.lit 9,.copy 3 33],
      [.copy 7 80,.copy 9 60],[.copy 60 72,.copy 2 180],
      [.copy 2 30,.copy 5 17,.copy 1 34,.copy 4 27]]
  for r in [:6] do
    for (ts,id) in data.zipIdx do WBatchStudy.test r id ts
