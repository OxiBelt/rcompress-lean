import RCompress.Formats.Container.Rolling.FutureSource

namespace Experiments.OEBoundsStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "n,feeds,retired,transferred,starts,maxAvailable"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let src := Brotli.ordinary std
  for n in [1,17,1008,1009,2017,4096] do
    let packets := Brotli.Growth.Trim.sample ⟨10,false⟩ (List.replicate 77 66) (List.replicate n 77)
    let mut checks := 0
    let mut released := 0
    let mut advanced := 0
    let mut initial := 0
    let mut peak := 0
    for pol in [Strategy.terminal,.minimax,.powers] do
      let mut f := Brotli.Growth.begin ⟨pol,n+77⟩ std.context src false
      for packet in [[]]++packets++[[],[0]] do
        let r := Brotli.Growth.Study.receive f packet
        let b := r.state.stored
        let a := origin r.state
        let d := Container.Rolling.after r.state
        f := Brotli.Growth.Trim.drain r
        unless a ≤ d && d == origin f.state && d ≤ b.size && b.size-b.tape.available == a do
          throw <| IO.userError "readable"
        if let .done .. := f.state then
          unless d == b.size && f.state.stored.tape.base.used == 0 do
            throw <| IO.userError "closed"
          released := released+1
        if let .start .. := f.state then initial := initial+1
        advanced := advanced+(d-a)
        peak := max peak b.tape.available
        checks := checks+1
    IO.println s!"{n},{checks},{released},{advanced},{initial},{peak}"

end Experiments.OEBoundsStudy
