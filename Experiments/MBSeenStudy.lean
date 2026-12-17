import RCompress.Formats.Brotli.Segmentation.ReachSets

namespace Experiments.MBSeenStudy

open RCompress Brotli Brotli.Segment

def paths (d : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (paths d k).flatMap fun xs => (List.range d).map (·::xs)

def run : IO Unit := do
  IO.println "states,length,paths,checked,reachable,accumulated"
  for d in [1,2,3,4] do
    let g : Segment.Graph Nat := ⟨d^d,table d [],List.range d,Segment.prepend d⟩
    let mut seen := []
    for n in [:7] do
      let ws := paths d n
      let live := (ws.map (table d)).eraseDups
      seen := (live++seen).eraseDups
      let mask := g.layer n
      let ever := g.through n
      unless (List.range g.bound).all (fun k =>
          mask.testBit k == live.contains k && ever.testBit k == seen.contains k) do
        throw <| IO.userError "reach"
      IO.println s!"{d},{n},{ws.length},{g.bound},{live.length},{seen.length}"

end Experiments.MBSeenStudy
