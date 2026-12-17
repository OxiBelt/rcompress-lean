import RCompress.Formats.Zstd.Catalogue.Relabel.PreservedHeader

namespace Experiments.NIKeepStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "newID,fieldBytes,initialForms,retainedSizes,unusedCleared"
  for id in [0,1,13,255,256,32767,32768,65535,65536,2^31,2^32-1] do
    let mut count := 0
    let mut clear := 0
    for tag in [0:4] do
      for size in [0:4] do
        for single in [false,true] do
          for hash in [false,true] do
            for unused in [false,true] do
              let d := Descriptor.mk tag hash unused single size
              let old := RawHeader.mk d (if single then 0 else 107)
                (if tag == 0 then 0 else 1) (if d.sizeBytes == 0 then 0 else 19)
              let fresh := retag old id
              unless readHeader (fresh.bytes++[0,255]) == some (Relabel.rename old.meaning id,[0,255]) &&
                  fresh.wd == old.wd && fresh.size == old.size && fresh.desc.sizeBytes == d.sizeBytes &&
                  !fresh.desc.unused && admitted httpMax fresh.meaning == admitted httpMax old.meaning do
                throw <| IO.userError "header change"
              count := count+1
              if unused then clear := clear+1
    IO.println s!"{id},{Retarget.idWidth (Retarget.idTag id)},{count},{count},{clear}"

end Experiments.NIKeepStudy
