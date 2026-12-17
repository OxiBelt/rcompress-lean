import RCompress.Formats.Zstd.Catalogue.Relabel.ShortestField

namespace Experiments.NIEmitStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "oldBytes,id,candidates,minimumField,minimumHeader,oldHeader"
  for tag in [0:4] do
    let h := RawHeader.mk ⟨tag,true,false,false,2⟩ 57 0 4096
    for id in [0,1,255,256,257,65535,65536,65537,2^31,2^32-1] do
      let output := retag h id
      let mut best := 19
      let mut count := 0
      for t in [0:4] do
        let z := {h with desc := {h.desc with dict := t},dict := id}
        if readHeader z.bytes == some (Relabel.rename h.meaning id,[]) then
          count := count+1
          best := min best z.bytes.length
      unless best == output.bytes.length &&
          best+h.desc.dictBytes == h.bytes.length+Relabel.charge id do
        throw <| IO.userError "header oracle"
      IO.println s!"{h.desc.dictBytes},{id},{count},{Relabel.charge id},{best},{h.bytes.length}"

end Experiments.NIEmitStudy
