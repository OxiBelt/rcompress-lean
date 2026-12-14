import RCompress.StudyBase
open RCompress Deflate Deflate.Split

structure View where
  mode : String
  width : Nat
  span : Nat
  bits : Nat
  bytes : Nat
  blocks : Nat
  fits : Nat
  indexed : Nat
  rows : Nat
  sharedFirst : Nat
  target : Nat
  peak : Nat

def View.better (x y : View) : Bool :=
  let a := [x.bytes,x.blocks,x.fits,x.indexed,x.rows,x.peak]
  let b := [y.bytes,y.blocks,y.fits,y.indexed,y.rows,y.peak]
  a != b && (a.zip b).all (fun (u,v) => u ≤ v)

def data (name : String) (xs : Bytes) : IO Unit := do
  let mut alternatives := #[]
  for (w,k) in [(max 1 xs.length,1),(32768,1),(32768,2),(16384,2),(8192,4)] do
    let a := Cut.grid w [] xs
    let best := Split.Shared.solve a 65536 16 k [.strict]
    let shared := Split.pick xs best
    let copies := Split.Shared.builds a k
    let initial := Split.Shared.starts a k
    let target := Split.Shared.targets a k
    let rows := Split.Shared.rows a k 1
    let fits := 2*arcs a k
    let n := xs.length
    let blocks := if (best.cost+7)/8 ≥ Training.storeSize n then max 1 ((n+65534)/65535)
      else best.rev.length
    unless rows ≤ 2*copies && initial ≤ target && copies ≥ n &&
        best.cost == position 0 best.rev.reverse do throw <| IO.userError "shared accounting"
    alternatives := alternatives.push (View.mk "fresh" w k best.cost shared.length blocks
      fits copies (2*copies) copies target (n+1))
    alternatives := alternatives.push (View.mk "reuse" w k best.cost shared.length blocks
      fits n rows initial target (2*(n+1)))
  for x in alternatives do
    let ok := !alternatives.any (fun y => y.better x)
    IO.println s!"{name},{x.mode},{x.width},{x.span},{x.bits},{x.bytes},{x.blocks},{x.fits},{x.indexed},{x.sharedFirst},{x.target},{x.rows},{x.peak},{ok}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,index,width,span,plan_bits,bytes,blocks,fits,index_positions,primary_rows,segment_bytes,total_rows,table_ceiling,frontier"
  if args.isEmpty then
    for name in Experiments.Shifts.cases do
      let some xs := Experiments.Shifts.generated name | throw <| IO.userError "generator"
      data name xs
  for file in args do
    data ((System.FilePath.mk file).fileName.getD file) (← IO.FS.readBinFile file).toList
