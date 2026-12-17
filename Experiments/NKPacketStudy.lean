import RCompress.Formats.Container.Roundtrip
import RCompress.Formats.Brotli.Store
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Container.Profiles.FlagStream

namespace Experiments.NKPacketStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "bytes,partitions,emptyParts,preserved,accepted"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let p : Policy := {}
  for n in [0,1,2,3,4,5,6,7,8,9,16,24,32,64] do
    let xs := (Store.wrap {} .raw (List.replicate (n-9) 65)).take n
    let mut count := 0
    let mut empty := 0
    let mut accepted := 0
    for i in [0:xs.length+1] do
      for j in [i:xs.length+1] do
        let parts := [[],xs.take i,[],(xs.drop i).take (j-i),xs.drop j,[]]
        let converted := carry 5 parts
        unless converted.map List.length == parts.map List.length &&
            converted.flatten == Profiles.convert xs && carry 5 converted == parts do
          throw <| IO.userError "boundary change"
        let a := Container.Stream.Extraction.decode p std 64 128 parts
        let b := Container.Stream.Extraction.decode (switched p) std 64 128 converted
        unless a == b do throw <| IO.userError "output"
        if a.isSome then accepted := accepted+1
        count := count+1
        empty := empty+(parts.filter List.isEmpty).length
    IO.println s!"{xs.length},{count},{empty},{count},{accepted}"

end Experiments.NKPacketStudy
