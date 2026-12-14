import RCompress.StudyBase
open RCompress Deflate Deflate.Split LZ

structure Trial where
  name : String
  width : Nat
  span : Nat
  cost : Nat
  bytes : Nat
  blocks : Nat
  catalog : Nat
  target : Nat
  indexed : Nat
  rows : Nat
  fits : Nat
  choices : String
  stored : Bool

def Trial.dominates (a b : Trial) : Bool :=
  a.bytes ≤ b.bytes && a.blocks ≤ b.blocks && a.indexed ≤ b.indexed && a.rows ≤ b.rows &&
  a.fits ≤ b.fits && (a.bytes < b.bytes || a.blocks < b.blocks || a.indexed < b.indexed ||
    a.rows < b.rows || a.fits < b.fits)

def describe : Piece → String
  | .plain xs => s!"s{xs.length}"
  | .fixed ts => "f" ++ toString (ts.foldl (fun n t => n+t.size) 0)
  | .dynamic _ _ ts => "d" ++ toString (ts.foldl (fun n t => n+t.size) 0)

def oneTrial (xs : Bytes) (width span : Nat) (strict : Bool) : IO Trial := do
  let a := Cut.grid width [] xs
  let make := if strict then learned 65536 16 [.strict]
    else once (Training.greedy 65536 16) Reprice.coder
  let best := plan (family make) a span
  let actual := pick xs best
  let n := a.size
  let storeWins := (best.cost+7)/8 ≥ Training.storeSize n
  let sizes := if storeWins then "stored" else
    String.intercalate "+" (best.rev.reverse.map describe)
  let count := if storeWins then max 1 ((n+65534)/65535) else best.rev.length
  unless actual.length == min ((best.cost+7)/8) (Training.storeSize n) do
    throw <| IO.userError "block price"
  let candidates := arcs a span
  let data := visits a span (fun i j => a.endAt j - a.endAt i)
  let old := visits a span (fun i _ => min 32768 (a.endAt i))
  let indexes := data + old
  let rows := if strict then 2*indexes else data
  return ⟨if strict then "strict" else "greedy",width,span,best.cost,actual.length,count,candidates,
    data,indexes,rows,(if strict then 2 else 1)*candidates,sizes,decide storeWins⟩

def report (name : String) (xs : Bytes) : IO Unit := do
  let mut results := #[]
  for strict in [false,true] do
    let single ← oneTrial xs (max 1 xs.length) 1 strict
    results := results.push single
    for (width,span) in [(32768,1),(32768,2),(16384,2),(8192,4)] do
      let r ← oneTrial xs width span strict
      unless r.bytes ≤ single.bytes do throw <| IO.userError "regression"
      results := results.push r
  for r in results do
    let ok := !results.any (fun s => s.dominates r)
    IO.println s!"{name},{r.name},{r.width},{r.span},{r.cost},{r.bytes},{r.blocks},{r.catalog},{r.target},{r.indexed},{r.rows},{r.fits},{r.choices},{r.stored},{ok}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,parser,width,span,plan_bits,bytes,blocks,candidates,segment_bytes,index_positions,row_ceiling,fits,trace,stored_fallback,frontier"
  if args.isEmpty then
    for name in Experiments.Shifts.cases do
      let some xs := Experiments.Shifts.generated name | throw <| IO.userError "shift input"
      report name xs
  for file in args do
    report ((System.FilePath.mk file).fileName.getD file) (← IO.FS.readBinFile file).toList
