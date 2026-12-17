import RCompress.Formats.Shared.Search.Share.JointThreshold

namespace Experiments.LZBothStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let js := jobs d.transforms
  let fs := families js
  IO.println "length,volume,targets,families,active,stable,saved"
  for n in [4,6,8,12,18,24] do
    let b := band d n
    let targets := (List.range 8).filterMap fun i => d.get n (i*b.size)
    for k in [0,1,2,3,4,8,16] do
      let xs := batches targets k
      let decideNow := trained {} xs b n js
      let mut opened := 0
      let mut retain := 0
      let mut used := 0
      for f in fs do
        let members := Share.members js f
        let t := prices {} b.size n xs f
        let g := surplus b.size (Pricing.load n targets members) k
        let keep := t.keepTie members
        unless g == t.gain members &&
            t.cost members decideNow == t.cost members keep &&
            Share.active decideNow members == decide (b.size < g) do
          throw <| IO.userError "loaded"
        if Share.active decideNow members then opened := opened+1
        if Share.active keep members then retain := retain+1
        used := used+(g-b.size)
      IO.println s!"{n},{k},{xs.length},{fs.length},{opened},{retain},{used}"

end Experiments.LZBothStudy
