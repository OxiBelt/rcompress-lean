import RCompress.Algorithms.Reservation.CompactStreams
import RCompress.Experiments.Shared

namespace Experiments.OCDecodeStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study
open RCompress.Brotli.Growth.Trim

def run : IO Unit := do
  IO.println "mode,output,wire,checks,correct,short,invalid"
  let some std := standard | throw <| IO.userError "standard"
  let raw := (List.range 129).map Nat.toUInt8
  let d := {Experiments.SharedVectors.custom with lz := raw}
  let tests := [("stored",raw,store raw),("word","(ijkl)".toUTF8.toList,Shared.One.emit 6 130 4),
    ("cross",[65,66,67,127,128,65,66],Experiments.SharedVectors.cross 5),
    ("prefix",raw.drop 62,Shared.One.emit 67 67 67)]
  for (tag,xs,wire) in tests do
    let mut valid := 0
    let mut denied := 0
    let mut suffix := 0
    for p in policies do
      for i in [0:wire.length+1] do
        let parts := [wire.take i,[],wire.drop i]
        let run := fun k chunks =>
          if tag == "stored" then Trim.decode ⟨p,k⟩ std.context (ordinary std) false chunks
          else Trim.shared ⟨p,k⟩ std false d.put chunks
        unless run xs.length parts == some xs do throw <| IO.userError s!"expected {tag}"
        valid := valid+1
        unless (run (xs.length-1) parts).isNone do throw <| IO.userError "short"
        denied := denied+1
        unless (run xs.length (parts++[[0]])).isNone do throw <| IO.userError "padding"
        suffix := suffix+1
    IO.println s!"{tag},{xs.length},{wire.length},{3*(wire.length+1)},{valid},{denied},{suffix}"

end Experiments.OCDecodeStudy
