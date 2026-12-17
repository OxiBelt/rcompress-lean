import RCompress.Formats.Shared.Search.Share.SharedInterval

namespace Experiments.LZShapeStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  IO.println "words,workloads,volumes,formula,observed,negativeStrict"
  let workload := (List.range' 1 5).flatMap fun t =>
    (List.range 9).map fun q => RowLoad.mk t q
  for w in [0,1,2,3,4,8] do
    let mut formula := 0
    let mut seen := 0
    let mut bad := 0
    for a in workload do
      for b in workload do
        for c in workload do
          let xs := [a,b,c]
          let test := w == 2 && decide (demanded 2 xs 1) &&
            surplus 2 xs 2 == 2 && xs.contains ⟨1,1⟩
          let mut rise := false
          let mut paused := false
          let mut gap := false
          let mut limit := w
          for k in [:10] do
            let score := surplus w xs k
            if score > w then
              if paused then gap := true
              rise := true
            else if rise then paused := true
            if limit < w && limit < score then bad := bad+1
            if k ≥ 2 then limit := min limit score
          unless test == gap do throw <| IO.userError "gap"
          if test then formula := formula+1
          if gap then seen := seen+1
    unless bad == 0 do throw <| IO.userError "recovery"
    IO.println s!"{w},{workload.length^3},10,{formula},{seen},{bad}"

end Experiments.LZShapeStudy
