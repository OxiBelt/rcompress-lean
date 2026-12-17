import RCompress.Formats.Brotli.Snapshots.ExactCardinality

namespace Experiments.MIExactStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "shift,ferment,pairs,firstOver32,firstOver40,firstOver41,firstOver42"
  for i in [:12] do
    let q := Snapshots.state i
    let cells := (List.range 32).map fun n => Snapshots.read (Snapshots.counts n) q
    let amount := Snapshots.read row31.cells q
    let firstAbove := fun b => cells.findIdx (fun x => 2^b < x)
    unless cells[31]? == some amount && amount ≤ 5517124793541 &&
        (List.range 31).all (fun n => cells[n]?.getD 0 ≤ cells[n+1]?.getD 0) do
      throw <| IO.userError "census"
    IO.println s!"{q.1},{q.2},{amount},{firstAbove 32},{firstAbove 40},{firstAbove 41},{firstAbove 42}"

end Experiments.MIExactStudy
