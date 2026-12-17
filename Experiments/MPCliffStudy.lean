import RCompress.Formats.Brotli.Snapshots.Order.HeaderCliff

namespace Experiments.MPCliffStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "pages,pairs,triggered,firstTotal,lastTotal,highestRise"
  for b in [1:66] do
    let mut count := 0
    let mut low := 0
    let mut high := 0
    let mut biggest := 0
    for p in [:4*(b-1)+1] do
      if p+2 > 4*(b-1) then continue
      let l := Point.mk (p+2) 0
      let r := Point.mk p 4
      if l.refineGap r 2 4 b then
        let s := p+4
        let diff := Point.directory b s - Point.directory b (s-1)
        unless b > 8 && diff ≥ 2 && 2^s.log2 == s do throw <| IO.userError "header"
        count := count+1
        if low == 0 then low := s
        high := s
        biggest := max biggest diff
    IO.println s!"{b},{4*(b-1)+1-2},{count},{low},{high},{biggest}"

end Experiments.MPCliffStudy
