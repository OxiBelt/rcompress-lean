import RCompress.Formats.Shared.Search.Share.SharedPrepared

namespace Experiments.LYPlanStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let b : Bank := ⟨16,fun i => [97,98,192,UInt8.ofNat i]⟩
  let js := (List.range 4).map fun i =>
    Job.mk ⟨[UInt8.ofNat i],.moving (i%2 == 0),[32]⟩ [(1,i),(65535,i+4),(32768,i+8)]
  let targets := js.flatMap fun j =>
    j.rows.flatMap fun (p,_) =>
      let out := (j.shape.atParam p).run (b.word 2)
      [out,out.reverse,out.dropLast]
  let baseline := js.map fun j => Length.preparePage b 4 j fewer
  IO.println "assignment,classes,sharedDirectories,queries,hits"
  for i in [:81] do
    let choose := fun j : Job =>
      let w := (j.shape.lead.headD 0).toNat
      match i / 3^w % 3 with
      | 0 => Share.Path.scan
      | 1 => .post
      | _ => .project
    let plan := groupPlan b 4 js choose
    let count := ((families js).filter fun f => Share.active choose (members js f)).length
    let mut ok := 0
    for out in targets do
      let found := Share.execute plan out
      unless found == Length.askAt baseline out do throw <| IO.userError "batch"
      if found.isSome then ok := ok+1
    IO.println s!"{i},{plan.length},{count},{targets.length},{ok}"

end Experiments.LYPlanStudy
