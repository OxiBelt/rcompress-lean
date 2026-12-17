import RCompress.Formats.Container.Rolling.ArchiveTraffic
import RCompress.Experiments.Archive

namespace Experiments.OEFoldStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,quantum,runs,frames,items,reads,rotations,maxOwed"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let w : Brotli.Window := ⟨10,false⟩
  for n in [256,1008,1009,2048,4096] do
    let initial := Brotli.Rolling.Echo.begin w (List.replicate n 11)
    let next := Brotli.Growth.Trim.raw (List.replicate n 12)
    for q in [0,n/3,n/2,n-1,n] do
      let body := [Experiments.Box.data .first initial (.br q),
        Experiments.Box.data .middle next (.keep q),
        Container.Piece.padding 0,Experiments.Box.data .middle next (.keep q),
        Experiments.Box.data .last [3] (.keep (3*n-3*q))]
      let encoded := Container.Frame.put 0 body
      let some frame := Container.Frame.parse encoded | throw <| IO.userError "parser"
      let mut hits := 0
      let mut bytes := 0
      let mut turns := 0
      let mut owed := 0
      for p in [Strategy.terminal,.minimax,.powers] do
        for cut in [0:frame.entries.length+1] do
          let items := frame.entries.take cut
          let some (last,r,t) := audit p {} std ({},3*n) items |
            throw <| IO.userError "observer"
          let some baseline := items.foldlM (step p {} std) ({},3*n) |
            throw <| IO.userError "base"
          unless last.2 == baseline.2 && last.1.collected == baseline.1.collected &&
              r ≤ Container.declared items + debt last.1.running &&
              t + rear last.1.running ≤ r do throw <| IO.userError "law"
          if cut == frame.entries.length then
            bytes := bytes+r
            turns := turns+t
          owed := max owed (debt last.1.running)
          hits := hits+1
      IO.println s!"{n},{q},{hits},3,{frame.entries.length},{bytes},{turns},{owed}"

end Experiments.OEFoldStudy
