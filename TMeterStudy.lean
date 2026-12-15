import RCompress.Formats.Container.TileQueueCost

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

namespace TMeterStudy

def trial (n d k : Nat) : IO Unit := do
  let gs := (List.range n).map fun i =>
    if (i/(k+1))%2 == 0 then blank 8 else marked 8
  let mut state := Fifo.start
  let mut peak := 0
  let mut total := 0
  let mut comparisons := 0
  let mut head := 0
  let mut direct := 0
  for (g,i) in gs.zipIdx do
    let after := Fifo.step 8 d state g
    let count := Fifo.movement 8 d state g
    peak := max peak count
    total := total+count
    comparisons := comparisons+Fifo.probes state after
    if after.low.head != [] && after.high.head != [] then head := head+1
    direct := direct+(min i (d-1))
    state := after
  let selected := Fifo.extract gs.reverse n [] state.best.starts
  let crossed := Fifo.visits n state.best.starts
  unless total+Fifo.delayed state == n && total ≤ n && comparisons ≤ 3*n &&
      state.best.starts.length ≤ n && crossed == n && selected.flatten == gs &&
      fees 8 d selected == state.best.bits do throw <| IO.userError "accounting"
  IO.println s!"{n},{d},{k+1},{total},{peak},{comparisons},{head},{direct},{selected.length},{crossed}"

end TMeterStudy

def main : IO Unit := do
  IO.println "blocks,depth,period,reversed,peak_batch,tests,price_tests,scan_price_tests,cuts,split_visits"
  for n in [0,1,31,128,513,4096] do
    for d in [1,2,4,8,16,64,128] do
      for k in [0,3,63] do TMeterStudy.trial n d k
