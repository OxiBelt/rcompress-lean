import RCompress.Formats.Container.Rolling.ScheduledChannel

namespace Experiments.OEPipeStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,window,cuts,intervals,bytes,empty,after"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let src := Brotli.ordinary std
  for n in [1,17,1008,1009,4096] do
    let w : Brotli.Window := ⟨10,false⟩
    let old := (List.range n).map fun i => UInt8.ofNat (13*i+3)
    let wire := Brotli.Rolling.Echo.begin w old
    let mut total := 0
    let mut checked := 0
    let mut empty := 0
    let mut last := 0
    for i in [0,1,wire.length/2,wire.length-1,wire.length] do
      let state := start .terminal n std.context src false
      let first := (state.flow.feed (wire.take i)).drain
      let offered := first.feed (wire.drop i)
      let b := offered.state.stored
      let beginAt := origin offered.state
      for lo in [beginAt,max beginAt (n/2),n,n+1] do
        for hi in [0,1,n/2,n,n+7] do
          let got := fetch b.tape b.size lo hi
          unless got == portion old lo hi do throw <| IO.userError "range"
          if got.isEmpty then empty := empty+1
          checked := checked+1
          total := total+got.length
      last := origin offered.drain.state
      unless last == n-w.size do throw <| IO.userError "suffix"
    IO.println s!"{n},{w.size},5,{checked},{total},{empty},{last}"

end Experiments.OEPipeStudy
