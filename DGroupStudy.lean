import RCompress.Formats.Deflate.DonorGrouping

open RCompress Wire LZ Deflate Deflate.Variant Deflate.Variant.Donor
namespace DGroupStudy

def check (name : String) (b : Dynamic.Books) (base : Base b) (ts : List Token) : IO Unit := do
  let bins := tally ts
  let all := candidates b bins
  let keys := Group.key base
  let selected := Partition.cache keys (score bins) all
  let mut best : Std.HashMap (List Nat) Nat := {}
  let mut total := 0
  let mut highest := 0
  for x in all do
    let k := keys x
    best := best.insert k (min (score bins x) (best.getD k (score bins x)))
    total := total+k.length
    highest := max highest k.length
  unless best.size == selected.length && selected.all (fun x => best[keys x]? == some (score bins x)) do
    throw <| IO.userError "groups"
  let some choice := Group.memo base ts | throw <| IO.userError "empty"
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
  IO.println s!"{name},{ts.length},{count258 ts},{all.length},{best.size},{total},{highest},{head.length},{p.span 0}"

def binary (m n : Nat) :=
  List.replicate m (Token.copy 1 258) ++ List.replicate n (Token.copy 1 257)

end DGroupStudy

def main (args : List String) : IO Unit := do
  IO.println "book,tokens,n258,edits,keys,labels,maximum,header,min_bits"
  for (m,n) in [(1,0),(1,1),(1,5),(8,31),(512,0)] do
    DGroupStudy.check "binary" Variant.Examples.missing285
      (by unfold Base Dynamic.CountsOK;decide +kernel) (DGroupStudy.binary m n)
  DGroupStudy.check "loss" steep deep_ok.1 (Donor.Test.input 1)
  DGroupStudy.check "deep" steep deep_ok.1 (DGroupStudy.binary 2 1)
  if !args.contains "--quick" then
    DGroupStudy.check "flat" extremal source_ready (DGroupStudy.binary 1 0)
    DGroupStudy.check "full" denseSource dense_base (DGroupStudy.binary 1 0)
