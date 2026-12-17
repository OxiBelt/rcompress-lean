import RCompress.Formats.Zlib.Preset.AcceptedFile

namespace Experiments.NCDemandStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "header,case,known,bytes,matching,accepted,outcome"
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  let d : Bytes := [3,2,1]
  for i in List.finRange 8 do
    let h := Opening.Direct.sample i true
    for (entry,kind) in [a,b,d].zipIdx do
      let file := Preset.echo h entry
      let some (id,body) := Wire.readBig 4 (file.drop 2) | throw <| IO.userError "field"
      unless file == Catalogue.word h id body do throw <| IO.userError "decomposition"
      for ds in [[],[a],[d],[a,b],[a,d],[d,a,b,d]] do
        let bucket := ds.filter (fun x => Adler.digest x == id)
        let all := Catalogue.oracle ds 3 file
        unless all == Catalogue.oracle bucket 3 file do throw <| IO.userError "bucket"
        let count := (bucket.filterMap fun x => Zlib.decode (some x) 3 file).length
        let summary := match all with
          | .absent => "none" | .single _ => "one" | .ambiguous => "conflict"
        IO.println s!"{i.val},{kind},{ds.length},{file.length},{bucket.length},{count},{summary}"

end Experiments.NCDemandStudy
