import RCompress.StudyBase
open RCompress Deflate Deflate.Reprice LZ

structure Total where
  before : Nat := 0
  after : Nat := 0
  eager : Nat := 0
  deferred : Nat := 0
  guided : Nat := 0
  guards : Nat := 0
  wins : Nat := 0
  losses : Nat := 0
  avoided : Nat := 0

def update (g : Graph) (f : Nat → Nat) (good : Nat → Bool) (acc : Total) (i : Nat) :=
  let js := g.eligible i
  let a := g.baseline i js
  let b := g.survey f good i 2 js
  { before := acc.before+a.bytes
    after := acc.after+b.bytes
    eager := acc.eager+a.sort
    deferred := acc.deferred+js.length
    guided := acc.guided+b.sort
    guards := acc.guards+b.guards
    wins := acc.wins + if b.bytes < a.bytes then 1 else 0
    losses := acc.losses + if a.bytes < b.bytes then 1 else 0
    avoided := acc.avoided + if b.sort == 0 && js.length > 0 then 1 else 0 : Total }

def report (name : String) (xs : Bytes) (slots depth : Nat) : IO Unit := do
  let task := indexed [] xs slots depth
  let s := task.start (Graph.order limits _ slots depth) coder
  let z := hard xs
  let ds := s.book.distances.toArray
  let ok := flags ds z
  let mut v := ({} : Total)
  for i in [:xs.length] do
    v := update task.graph (fromDistance ds z) (readyAt ok) v i
  let points := [("eager",Cost.mk v.before v.eager 0),("deferred",Cost.mk v.after v.deferred 0),
    ("guided",Cost.mk v.after v.guided v.guards)]
  let pareto := frontier (points.map Prod.snd)
  let names := String.intercalate "+" ((points.filter fun x => x.2 ∈ pareto).map Prod.fst)
  IO.println s!"{name},{xs.length},{slots},{depth},{ok.toList.count true},{v.before},{v.after},{v.eager},{v.deferred},{v.guided},{v.guards},{v.wins},{v.losses},{v.avoided},{names}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,n,slots,depth,certified_bands,eager_tests,deferred_tests,eager_sort,deferred_sort,guided_sort,guards,fewer_tests,more_tests,nonempty_bypass,frontier"
  if args.isEmpty then
    for n in [32,258,2048] do
      for d in [1,16,64] do
        for slots in [1,65536] do
          report "zeros" (List.replicate n 0) slots d
          report "period71" ((List.range n).map fun i => UInt8.ofNat (i%71)) slots d
          report "mixed" ((List.range n).map fun i => UInt8.ofNat ((i*i/11)%17)) slots d
  for file in args do
    let xs := (← IO.FS.readBinFile file).toList
    report ((System.FilePath.mk file).fileName.getD file) xs 65536 16
