import RCompress.Formats.Zlib.Preset.IdentifierBuckets

namespace Experiments.NCIdentStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "records,keys,probes,empty,one,several,largest,covered"
  for n in [0,1,2,3,4,8,16,31,33,64,129,256] do
    let ds := (List.range n).map fun i =>
      let t := List.replicate (i/4) (7:UInt8)
      if i%4 == 0 then Preset.a t else if i%4 == 1 then Preset.z t else [UInt8.ofNat i]
    let ids := (ds.map Adler.digest).eraseDups
    let db := Catalogue.select (Catalogue.frozen ds)
    let probes := (ids++[0,1,720901,2^32-1,2^32]).eraseDups
    let mut emptyCount := 0
    let mut one := 0
    let mut several := 0
    let mut largest := 0
    let mut total := 0
    for i in probes do
      let xs := db i
      let expected := (ds.filter fun d => Adler.digest d == i).map freeze
      unless xs == expected && xs.all (fun a => a.identifier.toNat == i && a.recent.length ≤ 32768) do
        throw <| IO.userError "index"
      if xs.length == 0 then emptyCount := emptyCount+1
      else if xs.length == 1 then one := one+1
      else several := several+1
      largest := max largest xs.length
      total := total+xs.length
    unless total == n do throw <| IO.userError "all"
    IO.println s!"{n},{ids.length},{probes.length},{emptyCount},{one},{several},{largest},{total}"

end Experiments.NCIdentStudy
