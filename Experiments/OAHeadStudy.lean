import RCompress.Algorithms.Reservation.BeginGrowth
import RCompress.Experiments.Interrupt
import RCompress.Formats.Brotli.Metadata

namespace Experiments.OAHeadStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "case,bytes,cuts,steps,misses,produced,atEnd"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let marker := Wire.pack (false :: Brotli.Meta.chunk true 1 [33,41,42])
  let samples := [("empty",store []),("metadata",marker),("stored",store [14,15,16]),
    ("coded",Experiments.Interrupt.five),("broken",[255,255,255,255])]
  for (name,wire) in samples do
    let mut steps := 0
    let mut misses := 0
    let mut emitted := 0
    let mut finished := 0
    for n in [0:wire.length+1] do
      let mut u := State.start std.context src false
      let mut s := Resume.Stage.start std.context src false
      let mut bs := Wire.unpack (wire.take n)
      for _ in [0:16] do
        let a := Rolling.read u bs
        let b := Resume.read s bs
        match a,b with
        | none,none =>
          misses := misses+1
          break
        | some (v,r),some (t,rest) =>
          unless r == rest && v.stored.size == t.produced && v.demand == t.demand &&
              v.rank == t.rank && Rolling.progress u v bs r == Resume.moves s t bs rest do
            throw <| IO.userError "alignment"
          steps := steps+1
          u := v
          s := t
          bs := r
        | _,_ => throw <| IO.userError "read"
      if let .done .. := u then finished := finished+1
      emitted := emitted+u.stored.size
    IO.println s!"{name},{wire.length},{wire.length+1},{steps},{misses},{emitted},{finished}"

end Experiments.OAHeadStudy
