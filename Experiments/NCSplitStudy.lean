import RCompress.Formats.Zlib.Preset.CataloguePackets

namespace Experiments.NCSplitStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "cinfo,kind,bytes,checks,absent,one,ambiguous"
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  let ds := [a,b,[9,8,7]]
  let db := Catalogue.compile ds
  for i in List.finRange 8 do
    let h := Opening.Direct.sample i true
    let words := [Preset.echo h a,h.bytes++Preset.envelope a Preset.vacant [],
      h.bytes++Preset.envelope a (Preset.probe 0) [1,1,1],Zlib.encode a,
      (Preset.echo h a).dropLast,Preset.echo h a++[0],[],h.bytes++[0,1,2]]
    for (src,kind) in words.zipIdx do
      let mut miss := 0
      let mut one := 0
      let mut conflict := 0
      for k in [0,2,3] do
        let ref := Catalogue.decode db k src
        let parts := src.map fun b => [b]
        unless Catalogue.packets ds k parts == ref do throw <| IO.userError "single bytes"
        for j in [:src.length+1] do
          let split := [src.take j,[],src.drop j]
          let z := Catalogue.packets ds k split
          unless z == ref do throw <| IO.userError "frame"
          match z with
          | .absent => miss := miss+1
          | .single _ => one := one+1
          | .ambiguous => conflict := conflict+1
      IO.println s!"{i.val},{kind},{src.length},{miss+one+conflict},{miss},{one},{conflict}"

end Experiments.NCSplitStudy
