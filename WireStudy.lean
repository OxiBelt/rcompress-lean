import RCompress.StudyBase
open RCompress Deflate Streaming

structure Record where
  chunk : Nat
  packets : Nat := 0
  silent : Nat := 0
  first : Nat := 0
  peakOutput : Nat := 0
  residual : Nat := 0
  writes : Nat := 0

def Record.add (r : Record) (endAt produced bits writes : Nat) :=
  { r with
    packets := r.packets+1
    silent := r.silent + if produced == 0 then 1 else 0
    first := if r.first == 0 && 0 < produced then endAt else r.first
    peakOutput := max r.peakOutput produced
    residual := max r.residual bits
    writes := r.writes+writes }

def Record.dominates (x y : Record) : Bool :=
  let a := [x.packets,x.first,x.peakOutput,x.writes]
  let b := [y.packets,y.first,y.peakOutput,y.writes]
  a != b && (a.zip b).all (fun (i,j) => i ≤ j)

def checkPiece (data : Array UInt8) (i : Nat) (out : Bytes) (inputBytes : Nat) : IO Unit := do
  unless out.length ≤ 1032*inputBytes && out.toArray == data.extract i (i+out.length) do
    throw <| IO.userError "wrong output or extent"

def examine (data raw : Array UInt8) (chunk : Nat) : IO Record := do
  let mut x := (Streaming.start {} [] data.size)
  let mut r : Record := {chunk}
  let mut outPos := 0
  for j in [:(raw.size+chunk-1)/chunk] do
    let bs := raw.extract (j*chunk) ((j+1)*chunk)
    let seen := j*chunk+bs.size
    match Streaming.feed {} x bs.toList with
    | .error why => throw <| IO.userError s!"unexpected {repr why}"
    | .done out left tail =>
      checkPiece data outPos out bs.size
      unless left == 0 && tail.isEmpty && seen == raw.size && outPos+out.length == data.size do
        throw <| IO.userError "final state"
      return r.add seen out.length 0 0
    | .more out next =>
      checkPiece data outPos out bs.size
      outPos := outPos+out.length
      unless next.mark.held.size ≤ 56 && next.history.cells.size == 32768 &&
          next.history.used == min 32768 outPos && next.left+outPos == data.size do
        throw <| IO.userError "resume state"
      r := r.add seen out.length next.mark.held.size (min 32768 out.length)
      x := next
  throw <| IO.userError "missing final block"

def report (name : String) (data raw : Array UInt8) (sizes : List Nat) : IO Unit := do
  let stats ← sizes.mapM (examine data raw)
  for r in stats do
    let keep := !stats.any (fun y => y.dominates r)
    IO.println s!"{name},{data.size},{raw.size},{r.chunk},{r.packets},{r.silent},{r.first},{r.peakOutput},{r.residual},{r.writes},{keep}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,bytes,compressed,chunk_bytes,calls,empty_calls,first_release_at,peak_out,peak_pending_bits,ring_writes,frontier"
  if args.isEmpty then
    for n in [0,1,2,17,64] do
      report s!"pulse{n}" (Array.replicate (1+1032*n) 65)
        (Peak.raw n).toArray [1,2,7,16,47,64,128]
    for w in [true,false] do
      report s!"header{if w then 32 else 30}" #[] (Live.Large.block w).toArray [1,2,4,8,16,64,512]
  for file in args do
    let data := (← IO.FS.readBinFile file).data
    let raw := (← IO.FS.readBinFile (file++".6.raw")).data
    report ((System.FilePath.mk file).fileName.getD file) data raw [64,512,4096,16384]
