import RCompress.Algorithms.Reservation.ReadGrowth
import RCompress.Experiments.Interrupt

namespace Experiments.OAReadStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "prior,staged,tests,hits,misses,acceptedBytes"
  let some std := standard | throw <| IO.userError "standard"
  let bits := Wire.unpack Experiments.Interrupt.five
  let some (head,r) := Rolling.read (.start std.context (ordinary std) false) bits |
    throw <| IO.userError "head"
  let some (payload,body) := Rolling.read head r | throw <| IO.userError "payload"
  let some (.body e _ last code cats left,rest) := Rolling.read payload body |
    throw <| IO.userError "trees"
  for n in [0,1,2,7,12,33] do
    for emitted in [0,1,3] do
      let sent := List.replicate n (73 : UInt8)
      let mut runs := 0
      let mut ok := 0
      let mut bytes := 0
      for pol in [Strategy.terminal,.minimax,.powers] do
        let a := Buffer.Batch.push (Buffer.create (pol.plan 128)) sent.toArray
        let b : Bank := ⟨⟨a.ring,Array.replicate emitted 99⟩,n,{}⟩
        let h := b.recover sent
        for k in [0,1,4,left,6] do
          for i in [0:rest.length+1] do
            let tail := rest.take i
            let worker := Rolling.command e b last code cats k tail
            let ref := Resume.readBody e h last code cats k tail
            unless worker.map (fun z => (z.1.stored.size,z.2)) ==
                ref.map (fun z => (z.1.produced,z.2)) do throw <| IO.userError "read"
            if let some (u,_) := worker then
              ok := ok+1
              bytes := bytes+(u.stored.size-b.size)
            runs := runs+1
      IO.println s!"{n},{emitted},{runs},{ok},{runs-ok},{bytes}"

end Experiments.OAReadStudy
