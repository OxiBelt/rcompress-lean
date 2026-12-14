import RCompress.StudyBase

open RCompress LZ

def ensure (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw <| IO.userError why

def localCheck : IO Unit := do
  let mut checks := 0
  for xs in Experiments.boundedWords 9 do
    let a := xs.toArray
    for slots in [1,17] do
      let g := Graph.indexed Deflate.limits a slots xs.length
      for i in [:a.size] do
        let expected := full Deflate.limits (before a i) (remaining a i)
        let candidates := g.edges i
        let pick := g.longestAt i
        ensure (expected.all (fun t => candidates.contains t && t.size ≤ pick.size) &&
          candidates.all (fun t => expected.contains t) && expected.contains pick)
          "indexed graph differs from byte oracle"
        checks := checks+1
      let ts := Graph.encode Deflate.limits slots xs.length [] xs
      ensure (LZ.decode Deflate.limits [] ts == some xs) "parser output"
  IO.println s!"checked {checks} match graphs against the LZ oracle"

def cost (ts : List Token) := tallyCost (directCharge Deflate.fixedPrice 16) ts

def wire (ts : List Token) := ((cost ts).bits+17)/8

def counterexamples : IO Unit := do
  let mut worse := 0
  let mut better := 0
  let mut total := 0
  let mut first := true
  let mut firstByte := true
  for n in [:15] do
    for xs in Experiments.words n do
      let a := xs.toArray
      let index := HashIndex.build 64 a
      let result (depth : Nat) :=
        let g : Graph := ⟨Deflate.limits,a,index,depth⟩
        Graph.parse (g.greedy (Graph.order Deflate.limits a 64 depth)) 0
      let near := result 1
      let more := result 8
      let bit1 := (cost near).bits
      let bit2 := (cost more).bits
      total := total+1
      if bit2 > bit1 then
        worse := worse+1
        if first || (firstByte && wire near < wire more) then
          IO.println s!"deeper loss {xs} bits={bit1}/{bit2}, bytes={wire near}/{wire more}"
          IO.println s!"depth1 {repr near}, depth8 {repr more}"
          first := false
          if wire near < wire more then firstByte := false
      if bit2 < bit1 then better := better+1
  IO.println s!"tested {total} binary parses, deeper wins {better}, losses {worse}"

structure Row where
  slots : Nat
  depth : Nat
  bytes : Nat
  commands : Nat
  visits : Nat
  compared : Nat
  baseline : Nat
  bits : Nat
  waves : Nat
  distance : Nat
  deriving Repr

/-- Three prefix loads, a head lookup and two writes per position.
    Each visited candidate and comparison costs one unit. -/
def Row.work (r : Row) := r.slots + 6*r.bytes + r.visits + r.compared

def Row.wireBytes (r : Row) := (r.bits+7)/8

def Row.noWorse (a b : Row) :=
  decide (a.slots ≤ b.slots ∧ a.work ≤ b.work ∧ a.wireBytes ≤ b.wireBytes ∧
    a.waves ≤ b.waves ∧ a.distance ≤ b.distance)

def Row.showRow (r : Row) (name : String) (all : List Row) : IO Unit := do
  let keep := all.all fun x => !x.noWorse r || r.noWorse x
  IO.println s!"{name},{r.bytes},{r.slots},{r.depth},{r.commands},{r.visits},{r.compared},{r.baseline},{r.work},{r.bits},{r.wireBytes},{r.waves},{r.distance},{keep}"

def survey (name : String) (a : Buffer) (slots : List Nat) (depths : List Nat) : IO Unit := do
  let mut all := []
  for m in slots do
    let index := HashIndex.build m a
    ensure (index.size == a.size) "missing index row"
    for depth in depths do
      let g : Graph := ⟨Deflate.limits,a,index,depth⟩
      let tokens := Graph.parse (g.greedy (Graph.order Deflate.limits a m depth)) 0
      let c := cost tokens
      let tally := g.measure 0 tokens
      ensure (tally.guarded ≤ depth*(a.size+3*tokens.length) &&
        tally.guarded ≤ tally.visits + tally.standard) "charge bound"
      let r : Row := ⟨m,depth,a.size,tokens.length,tally.visits,tally.guarded,tally.standard,
        c.bits+10,c.rounds,c.history⟩
      all := r::all
  for r in all.reverse do r.showRow name all

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    localCheck
    counterexamples
  IO.println "input,n,slots,depth,tokens,visits,guarded,ascending,work,bits,bytes,waves16,distance,front"
  if args.isEmpty then
    for k in [1,4,31,251,65521] do
      let a := ((List.range 8192).map (fun i => UInt8.ofNat ((i%k)*131+((i%k)/73)))).toArray
      survey s!"period-{k}" a [256,4096] [1,4,16,64]
  else
    for path in args do
      let buf ← IO.FS.readBinFile path
      let name := (System.FilePath.mk path).fileName.getD path
      survey name buf.data [4096,65536] [1,4,16,64]
