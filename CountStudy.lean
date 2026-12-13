import RCompress.Cost.RunTight
import RCompress.Cost.BurstBill
import RCompress.Cost.FieldPath
import RCompress.Cost.BlockAlphabet

open RCompress Wire Zstd Zstd.FSE

namespace CountStudy
open RCompress.Zstd.FSE.Fields

def cursor (k bits : Nat) (xs : Bytes) : FieldCursor :=
  let size := min k 7
  ⟨⟨bits%2^size,size⟩,xs,Nat.mod_lt _ (Nat.two_pow_pos _),Nat.min_le_right ..⟩

def flatten (x : Option (Nat × FieldCursor)) := x.map (fun (n,c) => (n,c.stream))

def oracle : IO Unit := do
  let mut cases := 0
  let mut bursts := 0
  let mut choices := 0
  for bits in [:8] do
    for data in [:2^bits] do
      for byte in [:256] do
        let c := cursor bits data [UInt8.ofNat byte,0]
        let head := c.stream.take 8
        let expected := head == List.replicate 8 true && (c.stream.drop 8).take bits == c.word.bits
        unless (burst c).isSome == expected && flatten (skip 0 c) == getZeros 64 c.stream do
          throw <| IO.userError "burst"
        let t := count c
        unless t.iterations + 3*t.full == visits c do throw <| IO.userError "saved groups"
        bursts := bursts + t.full
        for m in [2,3,5,16,33,62,128,257,511,513] do
          unless flatten (Fields.bound m c) == getBound m c.stream do throw <| IO.userError "threshold"
          choices := choices+1
        cases := cases+1
  let mut accepted := 0
  for word in [:65536] do
    let input := little 2 word
    let original := Compact.readTable 8 5 input
    unless Fields.readTable 8 (some 5) input == original &&
        Fields.readTable 8 none input == original do throw <| IO.userError "header"
    if original.isSome then accepted := accepted+1
  IO.println s!"{cases} cursor heads, {bursts} full groups, {choices} threshold cases, {accepted} of 65536 headers"

structure Bill where
  columns : Nat := 0
  offered : Nat := 0
  charged : Nat := 0
  active : Nat := 0
  tests : Nat := 0
  pairs : Nat := 0
  bursts : Nat := 0
  runs : Nat := 0
  probes : Nat := 0
  initial : Nat := 0

def header := "source,level,column,tables,suppliedBytes,descriptionBytes,unreadBytes,active,checks,scalarIterations,packedIterations,fullSkips,scalarFront,packedFront"

def Bill.row (s : Bill) (file level role : String) : String :=
  let used := s.pairs-3*s.bursts
  let beats := fun (a b x y : Nat) => a ≤ x && b ≤ y && (a < x || b < y)
  let scalar := !(beats used s.tests s.pairs 0)
  let packed := !(beats s.pairs 0 used s.tests)
  s!"{file},{level},{role},{s.columns},{s.offered},{s.charged},{s.offered-s.charged},{s.active},{s.tests},{s.pairs},{used},{s.bursts},{scalar},{packed}"

def compareHeader := "source,level,column,runs,scalarIterations,fastIterations,fullSkips,oldConditionTests,sweepConditionTests,oldByteTests,sweepByteTests,scalarFront,oldFront,sweepFront"

def Bill.sweepRow (s : Bill) (file level role : String) : String :=
  let used := s.pairs-3*s.bursts
  let fast := s.bursts > 0 || s.tests == 0
  let old := fast && s.tests == s.runs && s.probes == s.initial
  s!"{file},{level},{role},{s.runs},{s.pairs},{used},{s.bursts},{s.tests},{s.runs},{s.probes},{s.initial},true,{old},{fast}"

/-- Run the actual field readers while counting continuation checks. -/
def meter (xs : Bytes) (acc : Bill) : IO (FieldCursor × Bill) := do
  let some (v,start) := (FieldCursor.begin xs).read 4 | throw <| IO.userError "accuracy log"
  let mut c := start
  let mut mass := 2^(v+5)
  let mut bill := acc
  while mass > 0 do
    let some (x,r) := Fields.bound (mass+1) c | throw <| IO.userError "mass"
    c := r
    if x == 1 then
      let origin := c
      let mut probes := 0
      let mut flag := 0
      let mut full := 0
      repeat
        flag := flag+1
        if c.word.data+1 == 2^c.word.size && !c.rest.isEmpty then probes := probes+1
        if let some next := burst c then
          c := next
          full := full+1
        else
          let some (z,t) := c.read 2 | throw <| IO.userError "zero run"
          c := t
          if z < 3 then break
      let (n,remainder) := prefixBytes origin
      let looked := if origin.word.data+1 == 2^origin.word.size && !remainder.rest.isEmpty then 1 else 0
      let some (_,endAt) := skipOnce 0 origin | throw <| IO.userError "prefix sweep"
      unless full == n && probes ≥ n+looked && flag ≥ full+1 && endAt.word == c.word &&
          endAt.rest == c.rest do throw <| IO.userError "sweep"
      bill := {bill with
        tests := bill.tests+flag
        pairs := bill.pairs+flag+3*full
        bursts := bill.bursts+full
        probes := bill.probes+probes
        initial := bill.initial+n+looked
        runs := bill.runs+1}
    else
      mass := mass-(frequency x).natAbs
      bill := {bill with active := bill.active+1}
  return (c,{bill with offered := bill.offered+xs.length,charged := bill.charged+(xs.length-c.rest.length),columns := bill.columns+1})

def inspect (col : Seq.Column) (mode : Nat) (prior : Option Table) (xs : Bytes)
    (acc : Bill) : IO (Table × Bytes × Bill) := do
  let some (t,r) := Seq.readColumn col prior mode xs | throw <| IO.userError "column"
  if mode != 2 then return (t,r,acc)
  let baseline := Compact.readTable col.logMax (col.fuel xs) xs
  let (cursor,summary) ← meter xs acc
  unless baseline == some (t,r) && cursor.rest == r && cursor.word.size < 8 do
    throw <| IO.userError "end"
  return (t,r,summary)

def examples : IO Unit := do
  IO.println header
  for n in [2,3,4,5,6,12,16,32,256,1024,131068] do
    for suffix in [0,19,4096] do
      let tail := List.replicate suffix (137 : UInt8)
      let bytes := Wide.bytes n
      let (_,r,s) ← inspect Seq.ofc 2 none (bytes++tail) {}
      unless r == tail && s.charged == n && s.active == 2 do throw <| IO.userError "mismatch"
      IO.println (s.row s!"span-{n}" (toString suffix) "OF")

def profile (file level : String) (report : Bool) : IO Unit := do
  let word := (← IO.FS.readBinFile (file++"."++level++".zst")).toList
  let some frames := readSeries (word.length/8) word | throw <| IO.userError "frames"
  let mut stats : Seq.Triple Bill := ⟨{},{},{}⟩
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
    IO.println (if report then row.sweepRow file level name else row.row file level name)


end CountStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => CountStudy.oracle
  | ["--examples"] => CountStudy.examples
  | ["--sweep",file] =>
    IO.println CountStudy.compareHeader
    for level in ["1","3","9","19","w14"] do CountStudy.profile file level true
  | [file] =>
    IO.println CountStudy.header
    for level in ["1","3","9","19","w14"] do CountStudy.profile file level false
  | _ => throw <| IO.userError "CountStudy --oracle | --examples | --sweep FILE | FILE"
