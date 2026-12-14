import RCompress.StudyBase
open RCompress Deflate Deflate.Reprice LZ

structure Point where
  name : String
  bytes : Nat
  bits : Nat
  head : Nat
  passes : Nat
  retrains : Nat
  tokens : Nat
  waves : Nat
  history : Nat
  missing : Nat

def Point.dominates (a b : Point) : Bool :=
  a.bytes ≤ b.bytes && a.passes ≤ b.passes && a.retrains ≤ b.retrains &&
  a.waves ≤ b.waves && a.history ≤ b.history &&
  (a.bytes < b.bytes || a.passes < b.passes || a.retrains < b.retrains ||
   a.waves < b.waves || a.history < b.history)

variable {h xs : Bytes} {t : Task h xs}

def point (name : String) (steps fits absent : Nat) (s : State t) : Point :=
  let cost := tallyCost (directCharge (fun _ => 0) 16) s.tokens
  let bits := s.score
  ⟨name,(bits+7)/8,bits,s.header.length,steps,fits,s.tokens.length,cost.rounds,cost.history,absent⟩

def unseen (s : State t) (ts : List Token) :=
  let ls := s.book.literals.toArray
  let ds := s.book.distances.toArray
  ts.countP fun tok => price ls ds 49 tok ≥ 49

def survey (task : Task h xs) (s : State task) : List Point :=
  let a := freeze task s
  let b := learn task coder a.tokens a.here
  let c := prefer a b
  let d := pass coder task c .strict
  let e := pass coder task d .strict
  let ts := task.path s.book 8
  let u := learn task coder ts (task.reaches ..)
  let v := prefer s u
  let w := pass coder task v .strict
  let x := pass coder task w .strict
  [point "seed" 0 0 0 s,point "frozen" 1 0 0 a,point "retrained" 1 1 0 b,
   point "strict" 1 1 0 c,point "strict2" 2 2 0 d,point "strict3" 3 3 0 e,
   point "trial8" 1 1 (unseen s ts) u,point "explore8" 1 1 0 v,
   point "mixed2" 2 2 0 w,point "mixed" 3 3 0 x]

def report (name : String) (xs : Bytes) : IO Unit := do
  let task := indexed [] xs 65536 16
  let s := task.start (Graph.order limits _ 65536 16) coder
  let points := survey task s
  for p in points do
    let ok := !points.any (fun q => q.dominates p)
    IO.println s!"{name},{p.name},{p.bytes},{p.bits},{p.head},{p.bits-p.head-3},{p.passes},{p.retrains},{p.tokens},{p.waves},{p.history},{p.missing},{ok}"
  (← IO.getStdout).flush

def small (n : Nat) : IO Unit := do
  IO.println "word,paths,optimum,seed_body,strict_body,probe_body,seed_bits,frozen_bits,refit_bits,probe_bits"
  for xs in Experiments.boundedWords n do
    let task := indexed [] xs 1 32768
    let s := task.start (Graph.order limits _ 1 32768) coder
    let a := freeze task s
    let b := learn task coder a.tokens a.here
    let u := learn task coder (task.path s.book 2) (task.reaches ..)
    let perfect := bestPrice (Reprice.oracle [] xs)
    let orig := s.score-s.header.length-3
    let actual := b.score-b.header.length-3
    let trial := u.score-u.header.length-3
    unless perfect ≤ actual && actual ≤ orig && perfect ≤ trial && a.score ≤ s.score do
      throw <| IO.userError "joint body oracle"
    let name := String.join (xs.map toString)
    IO.println s!"w{name},{(enumerate limits [] xs).length},{perfect},{orig},{actual},{trial},{s.score},{a.score},{b.score},{u.score}"

def stress : IO Unit := do
  IO.println "sample,seed_bits,frozen_bits,refit_bits,frozen_body,refit_body,trial_bits,trial_missing"
  for j in [1:513] do
    let mut state := 305*j+7
    let mut xs := #[]
    for _ in [:32+(11*j)%256] do
      state := 48271*state%2147483647
      xs := xs.push (UInt8.ofNat ((state/127)%(2+j%7)))
    let task := indexed [] xs.toList 64 16
    let s := task.start (Graph.order limits _ 64 16) coder
    let f := freeze task s
    let u := learn task coder f.tokens f.here
    let v := learn task coder (task.path s.book 3) (task.reaches ..)
    IO.println s!"{j},{s.score},{f.score},{u.score},{f.score-f.header.length-3},{u.score-u.header.length-3},{v.score},{unseen s v.tokens}"

def main (args : List String) : IO Unit := do
  if let ["--oracle",n] := args then
    return ← small (n.toNat?.getD 8)
  if args == ["--stress"] then return ← stress
  IO.println "input,mode,bytes,bits,header,body,extra_searches,extra_fits,tokens,waves16,history,trial_unsupported_tokens,frontier"
  if args.isEmpty then
    report "empty" []
    report "unary" (List.replicate 2000 1)
    report "mixed" ((List.range 1024).map (fun i => UInt8.ofNat (i*i/11%17)))
  for file in args do
    let xs := (← IO.FS.readBinFile file).toList
    report ((System.FilePath.mk file).fileName.getD file) xs
