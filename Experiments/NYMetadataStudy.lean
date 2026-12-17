import RCompress.Algorithms.Reservation.GrowthOptional

namespace Experiments.NYMetadataStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "flags,bytes,header,wire,checks,headerChecksum,tailRejected"
  let xs : Bytes := [97,98,97,98,97,98,97,98,97]
  let ts := [Token.lit 97,.lit 98,.copy 2 7]
  let raw := Deflate.serializeFixed ts
  for n in [0:32] do
    let base : Gzip.Base := ⟨UInt8.ofNat n,12345,4,255⟩
    let header : Gzip.Header := ⟨base,
      if base.flag 2 then (Gzip.Subfield.mk 0x41 0x70 [1,2,3]).bytes else [],
      if base.flag 3 then [88,89] else [],if base.flag 4 then [36,37,38] else []⟩
    let wire := Gzip.wrap header xs raw
    let more := Gzip.encode [1,2,3]
    let mut tests := 0
    let mut checked := 0
    for s in [Strategy.terminal,.minimax,.powers] do
      for group in [0,1,2,8] do
        let run := Members.decode s group 8 12
        unless run (wire++more) == some (xs++[1,2,3]) && (run (wire++more++[0])).isNone do
          throw <| IO.userError "optional"
        tests := tests+1
        if base.flag 1 then
          let changed := wire.set 4 (wire[4]! ^^^ 1)
          unless (run changed).isNone do throw <| IO.userError "FHCRC"
          checked := checked+1
    IO.println s!"{n},{xs.length},{header.bytes.length},{wire.length},{tests},{checked},{tests}"

end Experiments.NYMetadataStudy
