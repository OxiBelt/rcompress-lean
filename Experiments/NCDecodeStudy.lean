import RCompress.Formats.Zlib.Preset.CatalogueDecoder

namespace Experiments.NCDecodeStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  let h := Opening.Direct.sample ⟨7,by decide⟩ true
  let original := Preset.echo h [1,2,1]
  let ds : List Bytes := [[1,2,1],[2,0,2],[3,2,1],[]]
  let db := Catalogue.compile ds
  IO.println "field,credit,variants,absent,one,ambiguous"
  for i in [:original.length] do
    for k in [0,2,3,4] do
      let mut missed := 0
      let mut unique := 0
      let mut many := 0
      for value in [:256] do
        let src := original.set i (UInt8.ofNat value)
        let answer := Catalogue.decode db k src
        unless answer == Catalogue.oracle ds k src do throw <| IO.userError "variant"
        match answer with
        | .absent => missed := missed+1
        | .single _ => unique := unique+1
        | .ambiguous => many := many+1
      IO.println s!"{i},{k},{256},{missed},{unique},{many}"

end Experiments.NCDecodeStudy
