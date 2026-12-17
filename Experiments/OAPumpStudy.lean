import RCompress.Algorithms.Reservation.GrowingPump
import RCompress.Experiments.Interrupt
import RCompress.Formats.Brotli.Metadata

namespace Experiments.OAPumpStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "case,limit,tests,paused,atEnd,invalidFill,replayed,peakStaged"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  let marker := Wire.pack (false :: Brotli.Meta.chunk true 1 [33,41,42])
  let samples := [("empty",store []),("metadata",marker),("stored",store [14,15,16]),
    ("coded",Experiments.Interrupt.five),("badFill",[255,255,255,255])]
  for (name,wire) in samples do
    for k in [0,1,3,4,5,7] do
      let mut tests := 0
      let mut done := 0
      let mut padding := 0
      let mut replay := 0
      let mut peak := 0
      for n in [0:wire.length+1] do
        let input := wire.take n
        let ref := (Resume.start std.context src false).feed k input
        for pol in [Strategy.terminal,.minimax,.powers] do
          let q : Settings := ⟨pol,k⟩
          let c := (Growth.begin q std.context src false).feed input
          unless c.suffix == ref.suffix && c.state.stored.size == ref.stage.produced &&
              c.state.rank == ref.stage.rank && c.state.demand == ref.stage.demand &&
              c.state.stored.size ≤ k do throw <| IO.userError "pump"
          if let .done .. := c.state then
            done := done+1
            if !(decide (Resume.EndFill c.suffix)) then padding := padding+1
          let again := c.feed []
          unless again.suffix == c.suffix && again.state.pending == c.state.pending do
            throw <| IO.userError "quiescence"
          peak := max peak c.state.pending.size
          tests := tests+1
          replay := replay+1
      IO.println s!"{name},{k},{tests},{tests-done},{done},{padding},{replay},{peak}"

end Experiments.OAPumpStudy
