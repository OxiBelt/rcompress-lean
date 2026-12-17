import RCompress.Formats.Zlib.Preset.SameStoppingPoint

namespace Experiments.NDCallsStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "length,members,order,credit,direct,projected,live,recoveries"
  let h := Zlib.Header.make 0 true
  let d : Bytes := [1,2,1]
  let e : Bytes := [2,0,2]
  for n in [1,2,5,16,64] do
    let raw := Deflate.serializeFixed (List.replicate n (Token.copy 3 3))
    let x := (List.replicate n d).flatten
    let body := raw++Wire.big 4 (Adler.digest x)
    let some task := Project.parse 8 body | throw <| IO.userError "parse"
    for r in [0,1,3,8,16] do
      let lead := List.replicate r d
      let groups := [lead++[d,e],d::e::lead,[e]++lead++[e],lead,[]::lead++[d,e]]
      for (ds,i) in groups.zipIdx do
        let images := Catalogue.frozen ds
        for k in [0,x.length] do
          let old := measure (Catalogue.cached h.window k body) .absent images
          let next := measure (screening h k task) .absent images
          unless old.called == next.called && old.positive == next.positive &&
              old.answer == resolve (Project.restore task h.window k) next.answer do
            throw <| IO.userError "stop"
          IO.println s!"{x.length},{ds.length},{i},{k},{old.called},{next.called},{next.positive},{reconstructions next.answer}"

end Experiments.NDCallsStudy
