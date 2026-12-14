import RCompress.StudyBase
open RCompress LZ Deflate LZ.Tape

structure Record where
  cap : Nat
  chunks : Nat
  maxOut : Nat
  first : Nat
  ringLoads : Nat
  localLoads : Nat
  writes : Nat
  transitions : Nat

def Record.dominates (a b : Record) : Bool :=
  let x := [a.maxOut,a.first,a.ringLoads,a.writes,a.chunks]
  let y := [b.maxOut,b.first,b.ringLoads,b.writes,b.chunks]
  x != y && (x.zip y).all (fun (m,n) => m ≤ n)

def actual (ts : List Token) (xs : Bytes) (cap : Nat) (e : Engine) : IO Unit := do
  let .ok (out,next) := batched limits [] xs.length cap e ts
    | throw <| IO.userError "replay error"
  unless out == xs && next.left == 0 && next.ring.retained == retain 32768 xs do
    throw <| IO.userError "content or history"

def row (ts : List Token) (cap : Nat) : Record := Id.run do
  let mut chunks := 0
  let mut peak := 0
  let mut first := 0
  let mut reads := 0
  let mut copied := 0
  let mut writes := 0
  let mut switches := 0
  for part in packetsOf cap ts do
    let v := account part
    if chunks == 0 then first := v.size
    chunks := chunks+1
    peak := max peak v.size
    reads := reads+v.loads
    copied := copied+v.copied
    writes := writes+min 32768 v.size
    switches := switches+v.crossings
  return ⟨cap,chunks,peak,first,reads,copied-reads,writes,switches⟩

def report (name : String) (xs : Bytes) : IO Unit := do
  let task := Reprice.indexed [] xs 65536 16
  let order := Graph.order limits xs.toArray 65536 16
  let seed := task.start order Reprice.coder
  let path := Reprice.Method.guided.run task order seed [.strict]
  let ts := path.tokens
  let all := account ts
  let mut records := #[]
  for n in [258,1024,4096,16384,32768,65536,131072,max 258 xs.length].eraseDups do
    let r := row ts n
    unless r.maxOut ≤ n && all.loads ≤ r.ringLoads && min 32768 xs.length ≤ r.writes &&
        r.ringLoads+r.localLoads == all.copied do throw <| IO.userError "load accounting"
    if n == 258 || n == 4096 || n == 65536 || n == max 258 xs.length then
      actual ts xs n splitEngine
    if n == 4096 then
      actual ts xs n serialEngine
      actual ts xs n (vectorEngine 16)
    records := records.push r
  for r in records do
    let ok := !records.any (fun q => q.dominates r)
    IO.println s!"{name},{xs.length},{ts.length},{r.cap},{r.chunks},{r.maxOut},{r.first},{r.ringLoads},{r.localLoads},{r.writes},{r.transitions},{ok}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,bytes,tokens,cap,packets,peak_out,first_out,ring_loads,output_loads,ring_stores,crossings,frontier"
  if args.isEmpty then
    for name in Experiments.Shifts.cases do
      let some xs := Experiments.Shifts.generated name | throw <| IO.userError "generator"
      report name xs
  for file in args do
    report ((System.FilePath.mk file).fileName.getD file) (← IO.FS.readBinFile file).toList
