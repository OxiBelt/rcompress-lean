import RCompress.StudyBase
open RCompress LZ Wire Deflate Deflate.Live

structure Reading where
  cap : Nat
  calls : Nat
  ahead : Nat
  bits : Nat

def Reading.dominates (x y : Reading) : Bool :=
  x.calls ≤ y.calls && x.ahead ≤ y.ahead && x.bits ≤ y.bits &&
    (x.calls < y.calls || x.ahead < y.ahead || x.bits < y.bits)

def report (name mode : String) (c : Codes) (ts : List Token) (data : Bytes) : IO Unit := do
  let tail : Bytes := [0xa1,0xff,0x16,0x54,0,4,5,6]
  let xs := data++tail
  let mut records := #[]
  for cap in [1,2,4,6,7,8] do
    let p : Machine.Refill.Problem Bool Token := ⟨bodyMachine c,cap,⟨false,[]⟩,xs⟩
    let (.done tokens r,cost) := p.measure | throw <| IO.userError "reader"
    unless tokens == ts && r == tail && cost.peak ≤ 64 &&
        data.length ≤ cost.loaded && cost.loaded < data.length+cap &&
        (cap != 1 || cost.calls == data.length) do throw <| IO.userError "refill bound"
    records := records.push (Reading.mk cap cost.calls (cost.loaded-data.length) cost.peak)
  for v in records do
    let frontier := !records.any (fun x => x.dominates v)
    IO.println s!"{name},{mode},{ts.length},{data.length},{v.cap},{v.calls},{v.ahead},{v.bits},{frontier}"
  (← IO.getStdout).flush

def runFile (name : String) (xs : Bytes) : IO Unit := do
  let task := Reprice.indexed [] xs 65536 16
  let order := Graph.order limits xs.toArray 65536 16
  let seed := task.start order Reprice.coder
  let path := Reprice.Method.guided.run task order seed [.strict]
  report name "fixed" fixed seed.tokens (fixedBody seed.tokens)
  report name "trained" (dynamic path.book) path.tokens (trainedBody path.book path.tokens)

def main (args : List String) : IO Unit := do
  IO.println "input,tree,tokens,body_bytes,limit,calls,ahead,peak_bits,frontier"
  if args.isEmpty then
    for name in Experiments.Shifts.cases do
      let some xs := Experiments.Shifts.generated name | throw <| IO.userError "generator"
      runFile name xs
  for file in args do
    runFile ((System.FilePath.mk file).fileName.getD file) (← IO.FS.readBinFile file).toList
