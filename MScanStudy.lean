import RCompress.Formats.Container.PeakColumns

open RCompress RCompress.Container Placement Trade Experiments.Box

namespace MScanStudy

def input (n mode : Nat) : List Piece :=
  (List.range n).flatMap fun i =>
    let v := Store.piece (List.replicate (if mode == 0 then 0 else (i*313+11)%128) (UInt8.ofNat i))
    if mode == 2 then [metadata .metadata [custom [UInt8.ofNat i]],v] else
      if mode == 3 then [v,.padding (i%37)] else [v]

def check (n mode : Nat) : IO Unit := do
  let ps := input n mode
  let slots := Joint.candidates ps
  let tape := Joint.live ps
  let reference := Trade.live ps
  let answer := efficient tape
  let visits := Joint.scanVisits ps
  let old := Joint.replayVisits ps
  unless tape == Joint.oracle ps && tape == slots.filterMap id && answer == Sweep.frontier tape &&
      slots == (Trade.candidates ps).map (Option.map (Joint.reprice ps)) &&
      slots.length == ps.length+1 && visits == 2*ps.length && old == ps.length*tape.length &&
      (decide (visits < old)) == (ps.length > 0 && tape.length > 2) do
    throw <| IO.userError "column equality"
  let minPeak := (tape.map (fun x => x.cost.queue)).min?.getD 0
  IO.println s!"{mode},{n},{ps.length},{reference.length},{slots.length-reference.length},{answer.length},{old},{visits},{minPeak}"

end MScanStudy

def main : IO Unit := do
  IO.println "pattern,rows,chunks,accepted,blocked,frontier,independent_visits,fused_visits,minimum"
  for mode in [:4] do
    for n in [0,1,2,3,7,16,64,127,256] do MScanStudy.check n mode
