import RCompress.Formats.Shared.Search.AllLengths

namespace Experiments.LXCeilingStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let ts := jobs d.transforms
  let raw := bases.map fun n => band d n
  let envelopes := ts.map fun j =>
    (bases.filter fun n => (band d n).size > 0 && j.shape.family.extent n > 0).map
      fun n => j.shape.extent n
  let maxQuery := ts.length
  IO.println "target,classes,feasible,possible,ungated,bound,constant"
  for size in [:39] do
    let feasible := envelopes.map (fun row => row.count size)
    let total := feasible.sum
    let constant := ts.filter fun j =>
      j.shape.lead.length+j.shape.trail.length == size &&
        (bases.any fun n => (band d n).size > 0 && j.shape.family.extent n == 0)
    let calls := (raw.map fun b => budget b.size fewer ts).sum
    unless feasible.all (· ≤ 1) && total ≤ d.transforms.size do
      throw <| IO.userError "cross-length charge"
    IO.println s!"{size},{maxQuery},{total},{feasible.count 1},{calls},{d.transforms.size},{constant.length}"

end Experiments.LXCeilingStudy
