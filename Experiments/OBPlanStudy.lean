import RCompress.Algorithms.Reservation.ReaderPolicies
import RCompress.Formats.Brotli.Store

namespace Experiments.OBPlanStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "mode,size,terminal,minimax,powers,front,policies,agreed"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for n in [1,2,3,4,7,15,31,41,127,255,257,511,1008,4097] do
    let part := fun i =>
      let head := if i == 0 then [false] else []
      Wire.pack (head ++ rawBlock head.length (List.replicate (n+i*2) (UInt8.ofNat (i+33))))
    let parts := (List.range 4).map part ++ [Wire.pack stop]
    let total := 4*n+12
    for (name,k) in [("exact",total),("large",65520),("short",total-1)] do
      let runs := policies.map fun pol => Growth.Study.log ⟨pol,k⟩ std.context src false parts
      let price := fun p => aggregate (Growth.Study.log ⟨p,k⟩ std.context src false parts)
      let dims := fun (p : Charge) => [p.grew,p.slots,p.writes,p.held,p.peak]
      let baselines := runs.map (fun x => dims (aggregate x))
      let mut passed := 0
      for rows in runs do
        let options := Growth.Study.choose k rows
        unless !options.isEmpty do throw <| IO.userError "empty frontier"
        for p in policies do
          let rank := dims (price p)
          let dominated := baselines.any fun alt =>
            (alt.zip rank).all (fun xy => xy.1 ≤ xy.2) && alt.sum < rank.sum
          unless options.contains p == !dominated do throw <| IO.userError "inefficient"
          passed := passed+1
      let menu := Growth.Study.choose k (runs.headD [])
      IO.println s!"{name},{n},{menu.contains .terminal},{menu.contains .minimax},{menu.contains .powers},{menu.length},{policies.length},{passed}"

end Experiments.OBPlanStudy
