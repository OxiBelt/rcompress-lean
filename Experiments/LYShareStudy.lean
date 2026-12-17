import RCompress.Formats.Shared.Search.Share.ThreePlans

namespace Experiments.LYShareStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let rs : List Row := [(32768,4),(1,2),(65535,1),(1,0)]
  let fs : List Family := [.moving true,.moving false,.fixed .identity,
    .fixed (.omitLast 3),.fixed (.omitFirst 5),.fixed (.all .ferment)]
  IO.println "family,population,queries,hits,wordKeys,postKeys"
  for (f,u) in fs.zipIdx do
    let j := Job.mk ⟨[46],f,[32]⟩ rs
    for w in [0,1,2,32,128,1024] do
      let b : Bank := ⟨w,fun i => [240,0,UInt8.ofNat i,97,UInt8.ofNat (i/256)]⟩
      let dir := b.compile f
      let a := Path.compile b j ∅ .scan
      let p := Path.compile b j ∅ .post
      let r := Path.compile b j dir .project
      let mut ok := 0
      for i in [:8] do
        for (param,_) in rs do
          let ys := (f.op param).run (b.word i)
          for target in [ys,ys.reverse,ys++[0]] do
            let hit := a target
            unless hit == p target && hit == r target do throw <| IO.userError "paths"
            if hit.isSome then ok := ok+1
      IO.println s!"{u},{w},96,{ok},{dir.size},{(ranks rs).size}"

end Experiments.LYShareStudy
