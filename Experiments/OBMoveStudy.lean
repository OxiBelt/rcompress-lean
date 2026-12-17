import RCompress.Algorithms.Reservation.CursorMotion
import RCompress.Experiments.Interrupt

namespace Experiments.OBMoveStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

def run : IO Unit := do
  IO.println "length,limit,states,next,paused,opened,unchanged"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let wire := Experiments.Interrupt.five
  for k in [0,1,4,5,6] do
    let mut tests := 0
    let mut next := 0
    let mut startCount := 0
    let mut unaffected := 0
    for i in [0:wire.length+1] do
      for j in [i:wire.length+1] do
        for pol in policies do
          let q : Settings := ⟨pol,k⟩
          let f := ((Growth.begin q std.context src false).feed (wire.take i)).drain
          let more := f.suffix ++ Wire.unpack ((wire.take j).drop i)
          match Growth.Study.step q f.control f.state more,Rolling.baseline k f.state more with
          | .next c a r,.more b t =>
            unless a.stored == b.stored && a.demand == b.demand && r == t &&
                c == enter q f.state f.control b do throw <| IO.userError "advance"
            if opening f.state then startCount := startCount+1 else unaffected := unaffected+1
            next := next+1
          | .wait a r,.pause b t =>
            unless a.stored == b.stored && a.rank == b.rank && r == t && r == more do
              throw <| IO.userError "wait"
            unaffected := unaffected+1
          | _,_ => throw <| IO.userError "decision"
          tests := tests+1
    IO.println s!"{wire.length},{k},{tests},{next},{tests-next},{startCount},{unaffected}"

end Experiments.OBMoveStudy
