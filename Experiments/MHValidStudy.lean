import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Shared.Masks.LegalPage

namespace Experiments.MHValidStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let t := Search.Length.Saturated.dict s
  let z : Dictionary := {t with transforms := #[]}
  let ds := [t,z,s.dict,t,z,t,s.dict]
  IO.println "layout,round,slots,orders,tests,hits"
  for (m,key) in [Tile.Layout.flat,.compact].zipIdx do
    for rnd in [:8] do
      let ps := ds.zipIdx.map fun (d,i) => Page.make m ((i+rnd)%8) d
      let mut cases := 0
      let mut hits := 0
      for idx in [:ds.length] do
        let some p := ps[idx]? | throw <| IO.userError "move"
        let a := p::ps.eraseIdx idx
        let b := p.dict::ds.eraseIdx idx
        for n in [4,7,16,24,31] do
          let mut origin := 0
          for d in b do
            for id in [origin-1,origin,origin+6,origin+d.capacity n-1,origin+d.capacity n] do
              let ans := Shelf.seek m n a id
              unless ans == Brotli.lookup n b id do throw <| IO.userError "choice"
              if ans.isSome then hits := hits+1
              cases := cases+1
            origin := origin+d.capacity n
      let mem := (ps.map Page.slots).sum
      IO.println s!"{key},{rnd},{mem},{ps.length},{cases},{hits}"

end Experiments.MHValidStudy
