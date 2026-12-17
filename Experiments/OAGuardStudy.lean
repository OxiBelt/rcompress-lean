import RCompress.Algorithms.Reservation.GrowthProgress

namespace Experiments.OAGuardStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "large,extra,attempts,terminal,refusedAtEnd,accepted,ffRejected"
  let some std := standard | throw <| IO.userError "standard"
  let src := ordinary std
  for ext in [false,true] do
    for extra in [[],[0],[255]] do
      let mut tests := 0
      let mut terminal := 0
      let mut rejected := 0
      let mut accepted := 0
      let mut ff := 0
      for i in [0:256] do
        let xs := UInt8.ofNat i :: extra
        let ref := Brotli.decode std.context src ext 0 xs
        for pol in [Strategy.terminal,.minimax,.powers] do
          let q : Settings := ⟨pol,0⟩
          let flow := ((Growth.begin q std.context src ext).feed [UInt8.ofNat i]).feed extra
          let got := if flow.finish then some flow.out.toList else none
          unless got == ref do throw <| IO.userError "finish"
          if let .done .. := flow.state then
            terminal := terminal+1
            if got.isNone then rejected := rejected+1
            if i == 255 && got.isNone then ff := ff+1
          if got.isSome then accepted := accepted+1
          tests := tests+1
      unless ff == 3 do throw <| IO.userError "bad fill witness"
      IO.println s!"{ext},{extra.head?.map toString |>.getD "none"},{tests},{terminal},{rejected},{accepted},{ff}"

end Experiments.OAGuardStudy
