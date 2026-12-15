import RCompress.Algorithms.ResponseSum

open RCompress Deflate Deflate.Describe
namespace DZLocalStudy

def readCurve (f : Number.Cache.Curve) (widths runs : Nat) :
    IO (List (Option Nat) × List Nat) := do
  let v := (List.range 8).map f
  let cold := f 0
  unless (cold.getD 0) ≤ 7*widths do throw <| IO.userError "cap"
  let live := (List.range' 1 7).map f
  if live.all (·.isNone) then
    unless cold.isNone do throw <| IO.userError "failed when enabled"
    return (v,[])
  let some first := f 1 | throw <| IO.userError "failure"
  let mut a := first
  let mut slope := (widths+runs)/12
  let mut deltas := []
  for i in [2:8] do
    let some b := f i | throw <| IO.userError "partial"
    unless a ≤ b && b-a ≤ slope do throw <| IO.userError "direction"
    let d := b-a
    if i == 2 && (first+d*69 > 7*widths || first < 8*d) then
      throw <| IO.userError "envelope"
    slope := d
    a := b
    deltas := d::deltas
  return (v,deltas.reverse)

def record (label : String) (b : Dynamic.Books) : IO Unit := do
  let bs := batches (Joint.input b)
  let zs := Joint.group bs 0
  let total := Finite.All.weight zs
  let mut seen : Std.HashSet (List (Option Nat)) := {}
  let mut changes : Std.HashSet (List Nat) := {}
  let mut essential := 0
  let mut denied := 0
  let mut peak := 0
  for (r,s,d) in Number.Cache.triples do
    let table := Number.Cache.summaries bs r s d
    let f := fun i => Number.Cache.evaluate i table
    let (row,delta) ← readCurve f total zs.length
    seen := seen.insert row
    if delta.isEmpty then
      denied := denied+1
    else
      changes := changes.insert delta
      peak := max peak (delta.headD 0)
      if row.headD none == none then essential := essential+1
  IO.println s!"{label},{total},{zs.length},{seen.size},{changes.size},{denied},{essential},{peak}"

end DZLocalStudy

def main (args : List String) : IO Unit := do
  IO.println "case,widths,runs,curves,slopes,infeasible,needs18,peak"
  if args.isEmpty then
    DZLocalStudy.record "sharp" Number.Cache.witness
    DZLocalStudy.record "peak" Finite.Test.exampleBook
    DZLocalStudy.record "empty" (Training.train [])
    DZLocalStudy.record "dense" Dynamic.dense
    for n in [7,15,21,28,32,50,95,104,120,130,199,255] do
      let ts := (List.range n).map (LZ.Token.lit ∘ UInt8.ofNat)
      DZLocalStudy.record s!"span{n}" (Training.train ts)
  else
    for f in args do
      let xs := (← IO.FS.readBinFile f).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      DZLocalStudy.record ((System.FilePath.mk f).fileName.getD f) (Training.train ts)
