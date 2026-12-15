import RCompress.Formats.Deflate.DCompactModel

open RCompress Wire LZ Deflate Deflate.Variant Deflate.Variant.Donor
namespace DCompactStudy

def check (name : String) (b : Dynamic.Books) (base : Base b) (ts : List Token) : IO Unit := do
  let bins := tally ts
  let all := candidates b bins
  let keys := Compact.idOf base
  let mut bags : Std.HashMap (List Nat) Nat := {}
  let selected := Partition.cache keys (score bins) all
  let mut best : Std.HashMap Nat Nat := {}
  let mut total := 0
  let mut highest := 0
  for x in all do
    let k := keys x
    best := best.insert k (min (score bins x) (best.getD k (score bins x)))
    let bag := Group.key base x
    if let some old := bags[bag]? then
      unless old == k do throw <| IO.userError "finer"
    bags := bags.insert bag k
    let bs := Describe.batches (Describe.Joint.input (revise base x.property))
    let reads := (Describe.Pulse.JointKey.Bucket.schedule bs).length
    unless k < 2^181 && reads ≤ 140 do throw <| IO.userError "resources"
    total := total+reads
    highest := max highest reads
  unless best.size ≤ bags.size && best.size == selected.length && selected.all (fun x => best[keys x]? == some (score bins x)) do
    throw <| IO.userError "groups"
  let some choice := Compact.memo base ts | throw <| IO.userError "empty"
  let z := revise base choice.property
  let head := Describe.Zeros.coder.encode z
  let p := piece base choice.property ts head
  let goal := shortest b ts
  let suffix := low 9 33
  let some (true,parsed,tail) := Variant.parseOne .complete 0 ts.length (p.bits 0 true++suffix)
    | throw <| IO.userError "parse"
  unless parsed.atoms == ts && tail == suffix && tokens b.ll b.dd (ts.length+1) goal ==
      some (ts,[]) && p.span 0 == 3+baseline b ts+head.length+score bins choice do
    throw <| IO.userError "wire"
  IO.println s!"{name},{ts.length},{count258 ts},{all.length},{bags.size},{best.size},{total},{highest},{head.length},{p.span 0}"

def binary (m n : Nat) :=
  List.replicate m (Token.copy 1 258) ++ List.replicate n (Token.copy 1 257)

end DCompactStudy

def main (args : List String) : IO Unit := do
  IO.println "book,tokens,n258,edits,bags,keys,reads,maximum,header,min_bits"
  for (m,n) in [(1,0),(1,1),(1,5),(8,31),(512,0)] do
    DCompactStudy.check "binary" Variant.Examples.missing285
      (by unfold Base Dynamic.CountsOK;decide +kernel) (DCompactStudy.binary m n)
  DCompactStudy.check "loss" steep deep_ok.1 (Donor.Test.input 1)
  DCompactStudy.check "deep" steep deep_ok.1 (DCompactStudy.binary 2 1)
  if !args.contains "--quick" then
    DCompactStudy.check "flat" extremal source_ready (DCompactStudy.binary 1 0)
    DCompactStudy.check "full" denseSource dense_base (DCompactStudy.binary 1 0)
