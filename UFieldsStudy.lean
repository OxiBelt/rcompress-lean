import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.DeferredKey

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "cap,paths,candidates,used_slots,zeros,peak_target"
  for d in [0,1,2,4,7,8,13] do
    let mut paths := 0
    let mut retained := 0
    let mut used := 0
    let mut top := 0
    for v in [Floor.Ten.source,Fuse.Tie.source,Post.Gap.source,List.replicate 9 0] do
      for ts in LZ.enumerate Group.limits [] v do
        paths := paths+1
        if Wave.Rebase.required ts > d then continue
        let s := Pattern.scan ts
        let f := s.fields
        unless f.restore == s && s.targets.all (fun x => 0 < x && x ≤ d) do
          throw <| IO.userError "slot"
        top := max top (max f.a (max f.b f.c))
        used := used+s.targets.length
        retained := retained+1
    IO.println s!"{d},{paths},{retained},{used},{3*retained-used},{top}"
