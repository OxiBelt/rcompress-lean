import RCompress.Formats.Container.PlacementPlanner

open RCompress RCompress.Container Placement Trade Experiments.Box

namespace TPlanStudy

def records (n : Nat) : List Piece :=
  (List.range n).flatMap fun i =>
    [metadata .metadata [custom [UInt8.ofNat i]],data .whole [UInt8.ofNat i]]

def varied (n : Nat) : List Piece :=
  (List.range n).flatMap fun i =>
    [.padding (i%4),data .whole (List.replicate ((i*41)%164) (UInt8.ofNat i))]

def inputs : List (String × List Piece) :=
  [("one",Frames.pieces 1),("short",Frames.pieces 16),("full",Frames.pieces 32),
   ("dense",Frames.pieces 128),("tagged",records 32),("padded",varied 48),
   ("ambiguous",Frames.boundary.front ++ Frames.boundary.back),
   ("repeat",Trade.Examples.spanAt false)]

def sameContent (a b : Archive) : Bool :=
  a.resources.map (fun r => (r.hidden,r.plain)) == b.resources.map (fun r => (r.hidden,r.plain)) &&
  a.notes.map (fun r => (r.kind,r.fields)) == b.notes.map (fun r => (r.kind,r.fields))

def run (std : Brotli.Standard) (name : String) (ps : List Piece) : IO Unit := do
  let budget := 100000
  let some original := extract {} std budget (Builder.emit {} ps)
    | throw <| IO.userError s!"fixture {name}"
  let rows := plan ps
  let manual := (List.range (ps.length+1)).filterMap (fun i => observe {} (Batch.gap ps i))
  unless rows == Sweep.frontier manual && !rows.isEmpty do
    throw <| IO.userError s!"front {name}"
  for old in manual do
    unless rows.any (fun a => decide (Covers a.cost old.cost)) do
      throw <| IO.userError "coverage"
  for row in rows do
    let xs := render ps {} row
    let some a := extract {} std budget xs | throw <| IO.userError s!"read {name}"
    unless xs.length == row.cost.bytes && sameContent a original &&
        (Batch.gap ps row.query).emit {} == some xs do throw <| IO.userError "wire"
    IO.println s!"{name},{ps.length+1},{manual.length},{row.query},{row.pos},{row.span},{row.cost.bytes},{row.cost.queue},{row.cost.available},{a.resources.length}"

end TPlanStudy

def main : IO Unit := do
  let some standard := Brotli.standard | throw <| IO.userError "RFC tables"
  IO.println "workload,cuts,admitted,query,position,span,file,queue,available,resources"
  for (name,ps) in TPlanStudy.inputs do TPlanStudy.run standard name ps
