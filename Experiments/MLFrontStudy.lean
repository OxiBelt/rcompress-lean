import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Pages.EndpointFrontier

namespace Experiments.MLFrontStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,trace,requests,order,period,retained,probes,readBytes,extracts,efficient"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch w 2048 n)
    let base := vs.eraseDups
    let queries := [[],List.range vs.length,List.replicate 128 0,
      (List.range 128).map (fun i => (43*i+19)%vs.length)]
    for (qs,t) in queries.zipIdx do
      let candidates := Ends.candidates vs base Ends.units qs
      let live := Ends.front candidates
      unless !live.isEmpty do throw <| IO.userError "empty"
      for ((o,u),b) in candidates do
        let efficient := live.any (fun x => x.1 == (o,u))
        let a := b.queries
        let beaten := candidates.any fun (_,z) =>
          z.retained ≤ b.retained && z.queries.probes ≤ a.probes &&
            z.queries.bytes ≤ a.bytes && z.queries.extracts ≤ a.extracts && z != b
        unless efficient != beaten && a.probes ≤ 3*qs.length && a.extracts ≤ 4*qs.length do
          throw <| IO.userError "frontier"
        IO.println s!"{n},{t},{qs.length},{Page.menu.idxOf o},{8*u},{b.retained},{a.probes},{a.bytes},{a.extracts},{efficient}"

end Experiments.MLFrontStudy
