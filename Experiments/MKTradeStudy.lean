import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.LayoutPrices

namespace Experiments.MKTradeStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "length,words,shared,pattern,requests,method,retained,probes,bytes,extracts,survives"
  for n in [4:25] do
    let count := population w.depths n
    let ws := (List.range count).map (w.fetch n)
    let stores := Palette.forms.map (fun m => Palette.prepare .compact 16 m ws)
    let accesses := [[],List.range count,List.replicate 128 0,
      (List.range 128).map (fun j => (j*43+19)%count)]
    for shared in [false,true] do
      for (qs,pattern) in accesses.zipIdx do
        let bills := stores.map fun a => quote shared a n qs
        let cost := fun f => bills[Palette.forms.idxOf f]?.getD ⟨0,⟨0,0,0⟩⟩
        let front := Palette.frontier cost
        unless !front.isEmpty do throw <| IO.userError "empty"
        for (f,j) in Palette.forms.zipIdx do
          let x := cost f
          let alive := front.contains f
          let beaten := bills.any fun y => y.retained ≤ x.retained &&
            y.queries.probes ≤ x.queries.probes && y.queries.bytes ≤ x.queries.bytes &&
            y.queries.extracts ≤ x.queries.extracts && y != x
          unless alive != beaten do throw <| IO.userError "dominance"
          let a := x.queries
          IO.println s!"{n},{count},{shared},{pattern},{qs.length},{j},{x.retained},{a.probes},{a.bytes},{a.extracts},{alive}"

end Experiments.MKTradeStudy
