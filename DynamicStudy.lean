import RCompress.StudyBase

open RCompress LZ Deflate Deflate.Training PrefixCode

structure Observation where
  mode : String
  size : Nat
  work : Nat
  mask : Nat
  waves : Nat
  history : Nat
  fields : String

def le (a b : Observation) :=
  a.size ≤ b.size && a.work ≤ b.work && a.mask ≤ b.mask && a.waves ≤ b.waves && a.history ≤ b.history

def onFront (xs : List Observation) (a : Observation) :=
  !xs.any fun b => le b a && !le a b

def maskBytes (n : Nat) := if n ≤ 1 then 0 else PM.bytes n n 13

def emitTrial (name : String) (ts : List Token) (work : Nat) : IO (List Observation) := do
  let b := train ts
  let hist := histogram b.literals.length (left ts)
  let dist := histogram b.distances.length (right ts)
  let l := (PM.active hist).length
  let d := (PM.active dist).length
  let masks := maskBytes l + maskBytes d
  let ll := PM.pathCost hist b.literals
  let dd := PM.pathCost dist b.distances
  let extra := extras ts
  let headerBits := (header b).length
  let price := ll + dd + extra
  let total := (price + headerBits + 10) / 8
  let exact := tallyCost (directCharge fixedPrice 16) ts
  let fixed := (exact.bits + 17) / 8
  let dense := PM.pathCost hist Deflate.Dynamic.dense.literals +
    PM.pathCost dist Deflate.Dynamic.dense.distances + extra
  unless price ≤ dense && total == (raw ts).length &&
      masks ≤ 1036 && hist.sum == ts.length+1 && dist.sum ≤ ts.length do
    throw <| IO.userError s!"price failure on {name}"
  let stats := s!"{ts.length},{b.literals.length},{b.distances.length},{l},{d},{headerBits},{ll},{dd},{extra},{dense}"
  return [⟨name++"-fixed",fixed,work,0,exact.rounds,exact.history,s!"{ts.length},,,,,,,,,{dense}"⟩,
    ⟨name++"-dynamic",total,work,masks,exact.rounds,exact.history,stats⟩]

def file (name : String) (xs : Bytes) : IO Unit := do
  let depth := 16
  let slots := 65536
  let n := xs.length
  let g := Graph.indexed limits xs.toArray slots depth
  let greedy := Graph.parse (Graph.greedy g (Graph.order _ _ _ _)) 0
  let measured := g.measure 0 greedy
  let cost := measured.visits+measured.guarded
  let table := RunEnds.table g.input
  let mut scans : Graph.Work := {}
  for i in [:n] do scans := scans.plus (g.measured (RunEnds.atPos table) i)
  let dp := Shortest.tokens (Shortest.fast [] xs slots depth)
  let dpcost := scans.visits+scans.compared+scans.priced+n
  let a ← emitTrial "literals" (xs.map Token.lit) 0
  let b ← emitTrial "greedy" greedy cost
  let c ← emitTrial "dp" dp dpcost
  let stored : Observation := ⟨"stored",storeSize n,0,0,LZ.rounds 16 n,0,",,,,,,,,,"⟩
  let choices := stored::(a ++ b ++ c)
  for m in choices do
    IO.println s!"{name},{n},{m.mode},{m.size},{m.work},{m.mask},{m.waves},{m.history},{m.fields},{onFront choices m}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,n,plan,bytes,search,masks,waves16,history,tokens,hlit,hdist,active_ll,active_d,header,ll_bits,d_bits,extras,dense_body,frontier"
  if args.isEmpty then
    file "empty" []
    file "run" (List.replicate 257 0)
    file "alphabet" ((List.range 256).map UInt8.ofNat)
  for arg in args do
    file ((System.FilePath.mk arg).fileName.getD arg) (← IO.FS.readBinFile arg).toList
