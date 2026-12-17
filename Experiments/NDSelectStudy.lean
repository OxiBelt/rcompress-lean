import RCompress.Formats.Zlib.Preset.SingleRecovery

namespace Experiments.NDSelectStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "catalogue,length,allowed,outputLimit,encoded,occurrences,choices,restored"
  let h := Zlib.Header.make 0 true
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  for n in [1,2,5,16,64,128] do
    let ts := List.replicate n (Token.copy 3 3)
    let x := (List.replicate n a).flatten
    let raw := Deflate.serializeFixed ts
    let body := raw ++ Wire.big 4 (Adler.digest x)
    let some task := Project.parse 8 body | throw <| IO.userError "parse"
    for (ds,id) in [[],[a],[b],[a,a],[b,a],[a,b,a],List.replicate 8 a].zipIdx do
      let ys := Catalogue.frozen ds
      for k in [x.length-1,x.length] do
        let ref := Catalogue.evaluate h k body ys
        let seen := ys.filterMap (Catalogue.cached h.window k body)
        let choices := seen.eraseDups
        let summary := Project.summarize task h.window k ys
        let q := reconstructions summary
        unless ref == Project.trial task h.window k ys && (q == 1) == (choices.length == 1) do
          throw <| IO.userError "recoveries"
        IO.println s!"{id},{x.length},{ys.length},{k},{body.length},{seen.length},{choices.length},{q}"

end Experiments.NDSelectStudy
