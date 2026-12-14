import RCompress.Cost.RisingHeaders
import RCompress.Cost.BudgetWork

open RCompress SeriesCost Zstd Retarget Archive

namespace ZTariffStudy

def equal (a b : List Bill) := a.length == b.length && a.all (fun x => b.contains x)

def measured (ts : List Task) (check : Bool) : IO (List Bill × Nat × Nat) := do
  let rows := ts.map Task.options
  let some s := Events.build fee rows | throw <| IO.userError "infeasible"
  let ordered := Events.sweep s
  let result := quick ts
  unless equal ordered result do throw <| IO.userError "dispatch"
  if check && !equal ordered (synchronize ts) then throw <| IO.userError "baseline"
  let live := s.events.filter (Events.natural s.low)
  let (_,tests) := Events.priced (Events.height s.events.length) live
  return (ordered,live.length,tests)

def grid : IO Unit := do
  IO.println "frames,changes,comparisons,points,cheap_bytes,floor_peak,floor_bytes,cheap_peak"
  for n in [1,2,3,8,16,64,255,512,1024,4096] do
    let (points,live,tests) ← measured (steps n) (n ≤ 64)
    let some a := points.head? | throw <| IO.userError "head"
    let some b := points.getLast? | throw <| IO.userError "end"
    unless points.length == n+1 && live == n && a.bytes == 7*n && b.bytes == 8*n &&
        a.peak == n+1024 && b.peak == 1024 do throw <| IO.userError "extremal"
    for (c,i) in points.zipIdx do
      unless c.bytes == 7*n+i && c.peak+i == n+1024 do throw <| IO.userError "step"
    IO.println s!"{n},{live},{tests},{points.length},{a.bytes},{b.peak},{b.bytes},{a.peak}"

def workload (files : List String) : IO Unit := do
  IO.println "mode,policy,short_path,headers,changes,sort_tests,points,cheap_bytes,floor_peak"
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let mut inputs := #[]
    for file in files do
      let bytes := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
      inputs := inputs ++ bytes.toArray
    let some ps := Archive.prepare http ⟨httpMax,none⟩ (2^32) inputs.toList
      | throw <| IO.userError "archive"
    for kind in ["preserve","optional","declare","grid"] do
      let allow : Select := match kind with
        | "preserve" => fun h => preserve h.content
        | "optional" => fun _ => anyForm
        | "declare" => fun _ => preserve (some 0)
        | _ => fun h => noSegment (preserve h.content)
      let ts := jobs allow ps
      let (front,live,cost) ← measured ts true
      unless equal (curve ps allow) (bills ps allow) do throw <| IO.userError "wire prices"
      let some low := front.head? | throw <| IO.userError "empty"
      let some high := front.getLast? | throw <| IO.userError "empty"
      IO.println s!"{mode},{kind},{ts.all Task.shared},{ts.length},{live},{cost},{front.length},{low.bytes},{high.peak}"

end ZTariffStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZTariffStudy.grid
  ZTariffStudy.workload args
