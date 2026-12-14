import RCompress.Experiments.PairMeta
open RCompress Brotli Resize

namespace BMetaStudy

def check (s : Standard) (dir : System.FilePath) (large : Bool) : IO Unit := do
  let levels := (List.range (if large then 53 else 15)).map fun i => Window.mk (i+10) large
  let mut casesRun := 0
  let mut saved := 0
  let mut most := 0
  let mut total := 0
  for w in levels do
    let msg := (List.range (w.bits+1)).map (fun i => (67*i).toUInt8)
    let data := if w.bits%3 == 0 then [] else if w.bits%3 == 1 then [42] else List.replicate 257 92
    let old := rawThenMetadata w msg data
    let profile : Profile := ⟨w,0,20⟩
    for next in levels do
      let edit := profile.patch old next 16
      let chosen := edit.apply old.toArray
      unless chosen == rawThenMetadata next msg data && profile.price old.length next == chosen.length &&
          decode s.context (ordinary s) large msg.length chosen == some msg do
        throw <| IO.userError "rephase"
      if w.bits == (if large then 62 else 17) then
        let name := s!"{if large then "large" else "ordinary"}-{next.bits}"
        IO.FS.writeBinFile (dir / (name ++ ".bin")) ⟨msg.toArray⟩
        IO.FS.writeBinFile (dir / (name ++ ".br")) ⟨chosen.toArray⟩
      casesRun := casesRun+1
      saved := saved + (old.length-edit.skip)
      total := total + edit.prefixBytes.length
      most := max most edit.prefixBytes.length
  IO.println s!"{large},{casesRun},{saved},{total},{most}"

end BMetaStudy

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "output directory"
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "large,layouts,retained,rewritten,max_prefix"
  BMetaStudy.check s dir false
  BMetaStudy.check s dir true
