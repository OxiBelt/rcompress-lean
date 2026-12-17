import RCompress.Formats.Container.Rolling.SourceOrigin

namespace Experiments.OECursorStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "n,policies,feeds,activeOrigin,advancedOnDrain,newBytes"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let src := Brotli.ordinary std
  let w : Brotli.Window := ⟨10,false⟩
  for n in [1,2,1007,1008,1009,2017,65537] do
    let samples := Brotli.Growth.Trim.sample w (List.replicate 1008 77) (List.replicate n 107)
    let mut checks := 0
    let mut live := 0
    let mut moved := 0
    let mut count := 0
    for p in [Strategy.terminal,.minimax,.powers] do
      let mut f := Brotli.Growth.begin ⟨p,1008+n⟩ std.context src false
      for data in samples do
        for packet in [data.take 1,[],data.drop 1] do
          let old := origin f.state
          let r := Brotli.Growth.Study.receive f packet
          unless origin r.state == old && r.state.stored.size-r.state.stored.tape.available == old do
            throw <| IO.userError "origin"
          if old > 0 then live := live+1
          count := count+r.out.size
          f := Brotli.Growth.Trim.drain r
          if origin f.state > old then moved := moved+1
          checks := checks+1
      unless f.finish do throw <| IO.userError "finish"
    IO.println s!"{n},3,{checks},{live},{moved},{count}"

end Experiments.OECursorStudy
