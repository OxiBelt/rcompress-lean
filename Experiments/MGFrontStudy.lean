import RCompress.Formats.Brotli.Segmentation.SnapshotDominance

namespace Experiments.MGFrontStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

open Tile.Bank

def run : IO Unit := do
  let w : WordList := ⟨[0,0,0,0,2,0,3,1,4],#[]⟩
  let ranks : List Request := [(4,1),(4,2),(6,0),(6,7),(7,1),(8,0),(8,6),(8,12),(8,14),(8,15)]
  IO.println "copies,patterns,checked,efficient,equalTails"
  for copies in [1,2,4,8,16] do
    let mut efficient := 0
    let mut tails := 0
    for mask in [:1024] do
      let base := ranks.zipIdx.filterMap fun (r,i) => if mask.testBit i then some r else none
      let trace := (List.replicate copies base).flatten
      let mut prev := []
      let bills := (List.range 20).map fun i => price w i trace
      for a in bills do
        let full := !bills.any fun b =>
          b.slots ≤ a.slots && b.work ≤ a.work && (b.slots < a.slots || b.work < a.work)
        let recLow := prev.all fun b : Bill => b == a || a.work < b.work
        unless full == recLow do throw <| IO.userError "record"
        if full then efficient := efficient+1
        if prev.contains a then tails := tails+1
        prev := a::prev
    IO.println s!"{copies},1024,20480,{efficient},{tails}"

end Experiments.MGFrontStudy
