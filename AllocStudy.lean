import RCompress.Formats.Deflate.MemberScan
import RCompress.Cost.OpenFront
import RCompress.Cost.EarnObserve

open RCompress Wire LZ Deflate Splice Collect

namespace AllocStudy

def source (p v : Nat) : IO Entry := do
  let xs := List.replicate ((p+6)%8) (255 : UInt8)
  let raw := pack (fixedBlock true (xs.map Token.lit) ++ low (padding p) v)
  let some [f] := Collect.file xs.length (Gzip.wrap {} xs raw) |
    throw <| IO.userError "input"
  return f

abbrev Pair := Nat × Nat

/-- Inspect the actual patch and output length of each aligned
    spelling. Keep distinct cost pairs even when dominated. -/
def oracle (f : Entry) (cap : Nat) : List Pair := Id.run do
  let p := Align.position f.segments
  let fixed := (List.range (cap+1)).map (fun n => List.replicate n Align.ten)
  let zeros := fixed.flatMap fun first =>
    let stop := p+10*first.length
    (List.range (2^padding (stop+3))).map fun k =>
      first ++ [Piece.stored (low (padding (stop+3)) k) []]
  let wide := (List.finRange 16).flatMap fun v => (List.finRange 8).map fun e => [Filler.block v e]
  let mut out := []
  for pad in fixed++zeros++wide do
    let all := f.segments++pad
    if pad.length ≤ cap && (Splice.encode 0 all).length%8 == 0 then
      let bytes := pack (Align.before 0 all)
      let price := ((f.raw.zip bytes).countP (fun z => z.1 != z.2),bytes.length)
      unless out.contains price do out := price::out
  return out

def cartesian : List (List Pair) → List Pair
  | [] => [(0,0)]
  | row::rows =>
    let tail := cartesian rows
    row.flatMap fun x => tail.map (fun y => (x.1+y.1,x.2+y.2))

def allLists (keys : List (Entry × List Pair)) : Nat → List (List (Entry × List Pair))
  | 0 => [[]]
  | n+1 => (allLists keys n).flatMap (fun tail => keys.map (·::tail))

def best (points : List Pair) (budget : Nat) :=
  (points.filter (fun u => u.1 ≤ budget)).minOn?
    (fun u => u.2*(budget+1)+u.1)

def exhaustive : IO Unit := do
  let mut tasks := 0
  let mut layouts := 0
  let mut budgets := 0
  let mut kept := 0
  for cap in [1,2,3] do
    let mut entries := #[]
    for i in List.finRange 8 do
      let (p,v) := EditBudget.source i
      let f ← source p v
      entries := entries.push (f,oracle f cap)
    for n in [:4] do
      for input in allLists entries.toList n do
        let all := cartesian (input.map Prod.snd)
        let fs := input.map Prod.fst
        let ts := Allocate.offers cap fs
        let curve := Allocate.curve ts
        let mut exact := #[]
        for k in [:2*n+2] do
          let left := best all k
          let es := Allocate.choose cap k ts
          let right := es.map fun output => (Allocate.edits output,(Allocate.transmit output).length)
          unless left == right do throw <| IO.userError s!"coverage {cap} {n} {k}"
          if let some a := left then
            unless exact.contains a do exact := exact.push a
          budgets := budgets+1
        unless exact.toList == curve do throw <| IO.userError "frontier"
        kept := kept+curve.length
        layouts := layouts+all.length
        tasks := tasks+1
  IO.println s!"{tasks} schedules, {layouts} distinct-price combinations, {budgets} budgets, {kept} frontier points"

def sample (key : String) (fs : List Entry) : IO Unit := do
  for cap in [1,2,3] do
    let ts := Allocate.offers cap fs
    for (used,size) in Allocate.curve ts do
      let some scripts := Allocate.choose cap used ts | throw <| IO.userError key
      let touched := Allocate.edits scripts
      let shared := (scripts.map fun s => s.edit.stop-1).sum
      let literals := (scripts.map fun s => s.edit.tail.length+1).sum
      unless touched == used && size == shared+literals && size == (Allocate.transmit scripts).length do
        throw <| IO.userError "allocation"
      IO.println s!"{key},{fs.length},{cap},{used},{size},{shared},{literals}"

def examples : IO Unit := do
  IO.println "group,boundaries,cap,changed,output,reused,literal"
  let mut all := #[]
  for p in [:8] do
    for h in Pad.patterns p do all := all.push (← source p (value h))
  sample "all" all.toList
  let mut one := #[]
  for i in List.finRange 8 do
    let (p,v) := EditBudget.source i
    one := one.push (← source p v)
  sample "one_each" one.toList

end AllocStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then AllocStudy.exhaustive else AllocStudy.examples
