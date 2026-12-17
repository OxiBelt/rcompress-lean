import RCompress.Algorithms.Reservation.GrowingCursor

namespace Experiments.OAStateStudy

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth

def run : IO Unit := do
  IO.println "large,bits,window,entries,shorter,maxQueue,noCells,unchanged"
  let ctx := contextTables
  let src : Sources := { staticLists := [] }
  for large in [false,true] do
    for bits in [10:(if large then 63 else 25)] do
      let h : Window := ⟨bits,large⟩
      let u := State.start ctx src large
      let some (v,tail) := Rolling.read u h.wire | throw <| IO.userError "window"
      unless tail.isEmpty && v.window == h.size do throw <| IO.userError "parse"
      let mut entries := 0
      let mut smaller := 0
      let mut peak := 0
      let mut noneHeld := 0
      let mut stable := 0
      for pol in [Strategy.terminal,.minimax,.powers] do
        for k in [0,1,2,512,4096,131071,2^24] do
          let q : Settings := ⟨pol,k⟩
          let c := enter q u (Buffer.init []) v
          unless c.pending == (pol.plan (min k h.size)).reverse &&
              c.pending.length ≤ (min k h.size).log2+2 && c.bill.held == 0 &&
              v.stored.tape.base.cells.isEmpty && v.stored.size ≤ v.demand do
            throw <| IO.userError "admission"
          if h.size > k then smaller := smaller+1
          if c.bill.held == 0 then noneHeld := noneHeld+1
          unless enter q v c (.done {} 0) == c do throw <| IO.userError "re-entry"
          stable := stable+1
          peak := max peak c.pending.length
          entries := entries+1
      IO.println s!"{large},{bits},{h.size},{entries},{smaller},{peak},{noneHeld},{stable}"

end Experiments.OAStateStudy
