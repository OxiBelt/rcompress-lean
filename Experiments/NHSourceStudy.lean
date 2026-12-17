import RCompress.Formats.Zstd.Catalogue.SourceFormat

namespace Experiments.NHSourceStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "label,bytes,magic,rawAccepted,formattedAccepted"
  for id in [0,1,32767,32768,65535,65536,2^31-1,2^31,2^32-1,2^32] do
    for n in [0,1,4,7,8,9,15,16,32,64] do
      for magic in [false,true] do
        let head := if magic then Wire.little 4 0xec30a437 else []
        let xs := (head ++ List.replicate n 0).take n
        let raw := Source.image .rfc (.raw id xs)
        let formatted := Source.image .rfc (.formatted xs)
        unless raw.isSome == decide (8 ≤ n ∧ id < 2^32) &&
            formatted.isNone && (raw.map (fun d => (d.id,d.content))) ==
            (if raw.isSome then some (id,xs) else none) do throw <| IO.userError "source mode"
        IO.println s!"{id},{n},{magic},{raw.isSome},{formatted.isSome}"

end Experiments.NHSourceStudy
