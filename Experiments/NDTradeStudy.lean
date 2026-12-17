import RCompress.Formats.Zlib.Preset.ProjectionTrade

namespace Experiments.NDTradeStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "length,catalogue,entries,calls,accepted,key,restores,checkRate,old,projected,strictWin"
  let h := Zlib.Header.make 0 true
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  let c : Bytes := [7,8,9]
  for n in [1,2,3,8,32,128] do
    let ts := List.replicate n (Token.copy 3 3)
    let x := (List.replicate n a).flatten
    let raw := Deflate.serializeFixed ts
    let t := Project.Task.mk ts (Wire.big 4 (Adler.digest x))
    let width := (Project.positions t h.window).length
    let groups := [[a],[a,b],[a,a,a,a],[c,c,a,c],List.replicate 8 c,List.replicate 8 a++[b]]
    for (ds,j) in groups.zipIdx do
      let m := Project.measure (screening h x.length t) .absent (Catalogue.frozen ds)
      for rate in [1,2,4,8,16] do
        let p : Project.Fees :=
          ⟨raw.length,n+width,x.length,rate*n,1,3+x.length⟩
        let old := p.old m
        let other := p.projected m width
        let win := decide (other < old)
        unless win == decide (p.setup m width < m.called*(p.parse+p.direct-p.inspect)) &&
          reconstructions m.answer ≤ m.positive do throw <| IO.userError "charges"
        IO.println s!"{x.length},{j},{ds.length},{m.called},{m.positive},{width},{reconstructions m.answer},{rate},{old},{other},{win}"

end Experiments.NDTradeStudy
