import RCompress.Formats.Container.PeakPlanner

open RCompress RCompress.Container Placement Trade Experiments.Box

namespace MPlanStudy

def cases : List (String × List Piece) :=
  [("lost",Joint.Examples.triple),
   ("middle",[Store.piece [],Store.piece (List.replicate 125 65),Store.piece []]),
   ("short",Frames.pieces 16),("dense",Frames.pieces 128),
   ("annotated",(List.range 32).flatMap fun i =>
     [metadata .metadata [custom [UInt8.ofNat i]],Store.piece [1,2,3]]),
   ("padded",(List.range 32).flatMap fun i =>
     [.padding (41*i%181),Store.piece (List.replicate (37*i%213) 1)]),
   ("repeat",Trade.Examples.spanAt false)]

def run (s : Brotli.Standard) (name : String) (ps : List Piece) : IO Unit := do
  let all := Joint.live ps
  let best := Joint.plan ps
  unless best == Sweep.frontier all && !best.isEmpty do throw <| IO.userError "optimality"
  for a in all do
    unless best.any (fun b => decide (Covers b.cost a.cost)) do
      throw <| IO.userError "coverage"
  for a in best do
    let bytes := render ps {} a
    let some value := extract {} s 65536 bytes | throw <| IO.userError "selection"
    let chunks := [bytes.take a.pos,(bytes.drop a.pos).take a.span,[],bytes.drop a.cost.available]
    unless bytes.length == a.cost.bytes && a.cost.available == a.pos+a.span &&
        Stream.Pressure.cost {} s 65536 Stream.full bytes == a.cost.queue &&
        (Stream.Packed.decode false {} s 65536 Stream.full chunks).map Prod.fst == some value do
      throw <| IO.userError "pressure"
    IO.println s!"{name},{ps.length},{all.length},{best.length},{a.query},{a.pos},{a.span},{a.cost.bytes},{a.cost.queue},{a.cost.available},{value.resources.length}"

end MPlanStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "workload,chunks,eligible,survivors,query,offset,span,file,variable_peak,available,resources"
  for (name,ps) in MPlanStudy.cases do MPlanStudy.run s name ps
