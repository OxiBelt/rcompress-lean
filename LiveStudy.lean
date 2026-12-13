import RCompress.Cost.LiveCost
import RCompress.Cost.BlockAlphabet

open RCompress Wire Zstd FSE

namespace LiveStudy

def compare (d : Description) (xs : Bytes) (maxLog slots : Nat) : IO Unit := do
  let some (parsed,tail) := readDescription maxLog slots xs | throw <| IO.userError "baseline"
  let es := Compact.entries 0 d.weights
  let dense := build d.log d.weights
  let plain := Compact.table d.log es
  let fused := Compact.fused d.log es
  unless d == parsed && plain == dense && fused == plain &&
      Compact.readTable maxLog slots xs == some (dense,tail) &&
      es.length ≤ 2^d.log && dense.cells.size == 2^d.log do
    throw <| IO.userError "table, state size or suffix"
  let some (_,r) := readLow 4 (unpack xs) | throw <| IO.userError "log"
  let start : Compact.Point := ⟨2^d.log,0,[],slots,r⟩
  let (last,steps) := Compact.finish start 0
  unless last.mass == 0 && last.rev.length ≤ 2^d.log && last.rev.reverse == es &&
      last.start == d.weights.length && steps ≤ d.weights.length &&
      byteTail last.bits == tail do throw <| IO.userError "frequency walk"

def variations (n : Nat) : List Int :=
  if n = 1 then [-1,1] else [Int.ofNat n]

def checkSet (values : Distribution) (width : Nat) : IO Nat := do
  let mut done := 0
  for mask in [:2^width] do
    let positions := (List.range width).filter mask.testBit
    if positions.length != values.length then continue
    let max := positions.getLast?.getD 0
    let ps := (List.range (max+1)).map fun i => values[positions.idxOf i]?.getD 0
    let d : Description := ⟨5,ps⟩
    compare d (d.bytes++[93,174]) 8 width
    done := done+1
  return done

def oracle : IO Unit := do
  let mut valid := 0
  for i in [1:32] do
    for a in variations i do
      for b in variations (32-i) do valid := valid+(← checkSet [a,b] 6)
      for j in [1:32-i] do
        for b in variations j do
          for c in variations (32-i-j) do valid := valid+(← checkSet [a,b,c] 6)
  let mut live := 0
  let mut high := 0
  for x in [:65536] do
    let bytes := little 2 x
    let base := readDescription 8 5 bytes
    let quick := Compact.readTable 8 5 bytes
    unless quick == base.map (fun (d,r) => (build d.log d.weights,r)) do
      throw <| IO.userError "two-byte words"
    let some (tag,r) := readLow 4 (unpack bytes) | throw <| IO.userError "tag"
    if tag ≤ 3 then
      let init : Compact.Point := ⟨2^(tag+5),0,[],5,r⟩
      let (last,_) := Compact.finish init 0
      unless last.credit ≤ init.mass && last.start+last.slots == 5 do throw <| IO.userError "envelope"
      high := max high last.rev.length
    if quick.isSome then live := live+1
  let mut steps := 0
  for l in [5:10] do
    for mass in [1:2^l] do
      let split := Split.normalized l mass
      let mut c := split.span 0
      for j in [:mass] do
        unless (c.width,c.base) == ((split.span j).width,(split.span j).base) do
          throw <| IO.userError "recurrence"
        c := Compact.next (2^l) c
        steps := steps+1
  IO.println s!"{valid} distributions, {live} of 65536 two-byte headers, peak {high}, {steps} intervals"

structure Stats where
  columns : Nat := 0
  count : Nat := 0
  active : Nat := 0
  dense : Nat := 0
  narrow : Nat := 0
  splits : Nat := 0
  selected : Nat := 0
  maxSpan : Nat := 0
  maxLive : Nat := 0

def Stats.add (s : Stats) (d : Description) : Stats :=
  let a := Compact.dense d.log d.weights
  let b := Compact.compact (Compact.entries 0 d.weights)
  ⟨s.columns+1,s.count+d.weights.length,s.active+b.normalize,s.dense+a.fields,s.narrow+b.fields,
    s.splits+a.normalize,s.selected+(decide (b.fields ≤ a.fields)).toNat,
    max s.maxSpan d.weights.length,max s.maxLive b.normalize⟩

def Stats.dominates (x y p q : Nat) := x ≤ p && y ≤ q && (x < p || y < q)

def header := "source,level,column,tables,positions,live,denseFields,compactFields,denseSplits,compactSplits,noLarger,maxSpan,maxLive,denseFront,compactFront"

def Stats.row (s : Stats) (file level role : String) : String :=
  let a := !Stats.dominates s.narrow s.active s.dense s.splits
  let b := !Stats.dominates s.dense s.splits s.narrow s.active
  s!"{file},{level},{role},{s.columns},{s.count},{s.active},{s.dense},{s.narrow},{s.splits},{s.active},{s.selected},{s.maxSpan},{s.maxLive},{a},{b}"

def examples : IO Unit := do
  IO.println header
  for b in [2,3,5,32,256,4096,131068] do
    let d := Wide.description b
    compare d (Wide.bytes b++[9,5]) 8 (symbolBudget b)
    IO.println ((({} : Stats).add d).row "span" (toString b) "OF")
  for l in [5:10] do
    let d := Description.mk l (List.replicate (2^l) 1)
    compare d (d.bytes++[8]) l (2^l)
    IO.println ((({} : Stats).add d).row "all" (toString l) "synthetic")

def inspect (col : Seq.Column) (mode : Nat) (prior : Option Table) (xs : Bytes)
    (acc : Stats) : IO (Table × Bytes × Stats) := do
  let some (t,r) := Seq.readColumn col prior mode xs | throw <| IO.userError "column"
  if mode != 2 then return (t,r,acc)
  let some (d,_) := readDescription col.logMax (col.fuel xs) xs | throw <| IO.userError "description"
  compare d xs col.logMax (col.fuel xs)
  return (t,r,acc.add d)

def profile (file level : String) : IO Unit := do
  let word := (← IO.FS.readBinFile (file++"."++level++".zst")).toList
  let some frames := readSeries (word.length/8) word | throw <| IO.userError "frames"
  let mut stats : Seq.Triple Stats := ⟨{},{},{}⟩
  for frame in frames do
    let .standard _ blocks _ := frame | continue
    let mut trees := none
    let mut prev : Option Seq.Tables := none
    for b in blocks do
      if b.kind != 2 then continue
      let some (_,next,raw) := Literals.read trees 131072 b.payload | throw <| IO.userError "literals"
      trees := next
      let some (count,tail) := Seq.readAmount raw | throw <| IO.userError "count"
      if count == 0 then continue
      let mode::data := tail | throw <| IO.userError "modes"
      let x := mode.toNat
      let (ll,a,ls) ← inspect Seq.ll (x/64) (prev.map Seq.Triple.ll) data stats.ll
      let (ofc,t,os) ← inspect Seq.ofc (x/16%4) (prev.map Seq.Triple.off) a stats.off
      let (ml,_,ms) ← inspect Seq.ml (x/4%4) (prev.map Seq.Triple.ml) t stats.ml
      stats := ⟨ls,os,ms⟩
      prev := some ⟨ll,ofc,ml⟩
  for (name,row) in [("LL",stats.ll),("ML",stats.ml),("OF",stats.off)] do
    IO.println (row.row file level name)

end LiveStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => LiveStudy.oracle
  | ["--examples"] => LiveStudy.examples
  | [file] =>
    IO.println LiveStudy.header
    for level in ["1","3","9","19","w14"] do LiveStudy.profile file level
  | _ => throw <| IO.userError "LiveStudy --oracle | --examples | FILE"
