import RCompress.Formats.Shared.Search.Share.StagedEntries

namespace Experiments.LYEntryStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let fs : List Family := [.moving true,.fixed (.omitLast 6),.fixed (.all .ferment)]
  let choices : List Selection := [fun _ => .scan,fun _ => .post,fun _ => .project,
    fun j => if j.shape.lead == [0] then .project else .post]
  IO.println "family,length,policy,classes,keys,queries,accepted"
  for (f,id) in fs.zipIdx do
    let js := (List.range 9).map fun i =>
      Job.mk ⟨[UInt8.ofNat i],f,[32]⟩ [(1,i),(32768,i+9)]
    for n in [4,6,9,16] do
      let b : Bank := ⟨64,fun i => List.replicate n (UInt8.ofNat (i+90))⟩
      for (sel,k) in choices.zipIdx do
        let qs := batch b n sel js f
        let dir := shared b n f sel js
        let mut ok := 0
        let mut checks := 0
        for (q,j) in qs.zip js do
          let ref := Length.preparePage b n j fewer
          for i in [0,1,63] do
            let out := (j.shape.atParam 1).run (b.word i)
            for target in [out,out.dropLast,out.reverse] do
              let result := q target.length target
              unless result == ref.ask target.length target do throw <| IO.userError "reuse"
              checks := checks+1
              if result.isSome then ok := ok+1
        IO.println s!"{id},{n},{k},{qs.length},{dir.size},{checks},{ok}"

end Experiments.LYEntryStudy
