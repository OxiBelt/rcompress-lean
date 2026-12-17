import RCompress.Formats.Container.Rolling.StoredPrefix
import RCompress.Spec.EchoCut
import RCompress.Experiments.Interrupt
import RCompress.Experiments.Shared

namespace Experiments.OEBaseStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "case,wire,attempts,steps,pauses,preserved"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let src := Brotli.ordinary std
  let dict := {src with lz := #[65,66,67,68]}
  let plain := Brotli.Rolling.Echo.begin ⟨10,false⟩ (List.replicate 1357 89)
  for (label,source,ext,wire) in [("run",src,false,Experiments.Interrupt.five),
      ("echo",src,false,plain++Brotli.Rolling.Echo.again 1008),
      ("shared",dict,true,Shared.One.emit 666 4 666)] do
    let mut queries := 0
    let mut same := 0
    for i in [0,1,2,3,wire.length/2,wire.length-1,wire.length] do
      let chunks := [wire.take i,wire.drop i]
      let mut f := Brotli.Growth.begin ⟨.minimax,4096⟩ std.context source ext
      for n in [0:2] do
        let packet := chunks[n]!
        let mut state := f.state
        let mut bits := f.suffix ++ Wire.unpack packet
        for _ in [0:32] do
          queries := queries+1
          match Brotli.Rolling.read state bits with
          | none => break
          | some (u,r) =>
            unless origin state == origin u do throw <| IO.userError "origin"
            state := u
            bits := r
            same := same+1
        f := (f.feed packet).drain
      unless f.finish do throw <| IO.userError "completion"
    IO.println s!"{label},{wire.length},{queries},{same},{queries-same},{same}"

end Experiments.OEBaseStudy
