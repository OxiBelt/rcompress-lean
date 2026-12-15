import RCompress.Formats.Deflate.DonorPartition

open RCompress Wire LZ Deflate Deflate.Variant Deflate.Variant.Donor
namespace DPreStudy

def check (name : String) (b : Dynamic.Books) (base : Base b) (ts : List Token) : IO Unit := do
  let bins := tally ts
  let all := candidates b bins
  let keys := Compact.idOf base
  let first := Indexed.first b ts
  let selected := Indexed.final base ts
  let mut reduced := 0
  for x in first do
    let bs := Describe.batches (Describe.Joint.input (revise base x.property))
    reduced := reduced+(Describe.Pulse.JointKey.Bucket.schedule bs).length
  let mut best : Std.HashMap Nat Nat := {}
  let mut total := 0
  let mut highest := 0
  for x in all do
    let k := keys x
    best := best.insert k (min (score bins x) (best.getD k (score bins x)))
    let bs := Describe.batches (Describe.Joint.input (revise base x.property))
    let reads := (Describe.Pulse.JointKey.Bucket.schedule bs).length
    unless k < 2^181 && reads ≤ 140 do throw <| IO.userError "resources"
    total := total+reads
    highest := max highest reads
  unless first.length ≤ all.length && reduced ≤ total && best.size == selected.length && selected.all (fun x => best[keys x]? == some (score bins x)) do
    throw <| IO.userError "groups"
  let some choice := Indexed.proposal base ts | throw <| IO.userError "empty"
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
  IO.println s!"{name},{ts.length},{count258 ts},{all.length},{first.length},{best.size},{total},{reduced},{highest},{head.length},{p.span 0}"

def binary (m n : Nat) :=
  List.replicate m (Token.copy 1 258) ++ List.replicate n (Token.copy 1 257)

end DPreStudy

def main (args : List String) : IO Unit := do
  IO.println "book,tokens,n258,edits,retained,keys,full_reads,filtered_reads,maximum,header,min_bits"
  if !args.isEmpty then
    for name in args do
      let xs := (← IO.FS.readBinFile name).toList
      let ts := (Training.shortest 65536 16).tokens [] xs
      let b := Proposal.input ts
      if ok : Proposal.eligible b then
        DPreStudy.check ((System.FilePath.mk name).fileName.getD "source")
          b (Proposal.prepared ok) ts
    return
  for (m,n) in [(1,0),(1,1),(1,5),(8,31),(512,0)] do
    DPreStudy.check "binary" Variant.Examples.missing285
      (by unfold Base Dynamic.CountsOK;decide +kernel) (DPreStudy.binary m n)
  DPreStudy.check "loss" steep deep_ok.1 (Donor.Test.input 1)
  DPreStudy.check "deep" steep deep_ok.1 (DPreStudy.binary 2 1)
  DPreStudy.check "flat" extremal source_ready (DPreStudy.binary 1 0)
  DPreStudy.check "full" denseSource dense_base (DPreStudy.binary 1 0)
