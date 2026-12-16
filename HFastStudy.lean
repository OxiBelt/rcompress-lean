import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.GroupedPlanner

open RCompress LZ Wave Zstd Backward

def main : IO Unit := do
  let mut data := [[],Floor.Ten.source,Post.Gap.source,Fuse.Tie.source]
  for n in [15,22,28] do
    data := data ++ [(List.range n).map (fun i => UInt8.ofNat (i%4)),
      (List.range n).map (fun i => UInt8.ofNat ((i*i+i/7)%2))]
  IO.println "case,n,width,depth,choices,plain,bytes,issues,credit_tests"
  for (v,id) in data.zipIdx do
    for w in [4,8] do
      let r : Joined.Request := ⟨v,17,3,w,16⟩
      let choices := Deferred.Route.options Deferred.Route.combined 16 r
      let mut total := 0
      let mut issues := 0
      let mut trials := 0
      unless !choices.isEmpty do throw <| IO.userError "empty"
      for a in choices do
        let wire := Fuse.Wire.frame r a
        let p := Fuse.Wire.framed r a
        unless p.1 == wire.length && wire.length ≤ v.length+9 &&
            Fuse.Wire.replay (Search.Wire.fresh r) a == some v do
          throw <| IO.userError "size"
        total := total+p.1
        issues := issues+p.2
        for mode in [WindowRule.rfc,.inclusive] do
          for k in [0,v.length-1,v.length,v.length+1] do
            let expected := if v.length ≤ k then some v else none
            unless Zstd.decode (Group.profile mode) k wire == expected do
              throw <| IO.userError "credit"
            trials := trials+1
      IO.println s!"{id},{v.length},{w},3,{choices.length},{choices.countP Option.isNone},{total},{issues},{trials}"
      (← IO.getStdout).flush
