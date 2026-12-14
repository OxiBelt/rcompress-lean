import RCompress.Experiments.DonorExamples
import RCompress.Experiments.DonorBody
import RCompress.Experiments.AliasEdges

open RCompress Wire LZ Deflate Deflate.Variant Deflate.Variant.Donor

namespace DSelectStudy

def trial (name : String) (b : Dynamic.Books) (base : Base b) (ts : List Token)
    (exactMode : Bool) : IO Unit := do
  let coder := if exactMode then Describe.Zeros.coder else Describe.standard
  let source := shortest b ts
  let cheap := leanest base ts
  let charged := winner base ts coder
  let best := result base ts coder
  let bodyOnly := piece base cheap.property ts (coder.encode (revise base cheap.property))
  let mut count := 0
  let mut lo := best.span 0 + 1
  let mut pay := best.span 0 + 1
  let mut worst := 0
  for i in [:285] do
    for split in [false,true] do
      let x := Choice.mk i split
      if ok : Can b x then
        if permits ts x then
          count := count+1
          let book := revise base ok
          let header := coder.encode book
          let data := body book.ll book.dd ts
          let block := piece base ok ts header
          pay := min pay data.length
          lo := min lo (block.bits 0 true).length
          worst := max worst (block.bits 0 true).length
  let chosen := revise base cheap.property
  let h : Bytes := [65]
  let k := (ts.map Token.size).sum
  let some (out,[]) := expand b.ll b.dd 1 h k source | throw <| IO.userError "history"
  let suffix : Bytes := [255,19,31]
  let raw := pack (best.bits 0 true)
  unless count == (candidates b (tally ts)).length && count > 0 && count ≤ 569 &&
      pay == (body chosen.ll chosen.dd ts).length && lo == best.span 0 &&
      lo ≤ bodyOnly.span 0 && readStream .complete 1 h k (raw++suffix) == some (out,suffix) do
    throw <| IO.userError "minimum"
  IO.println s!"{name},{exactMode},{ts.length},{count258 ts},{count},{cheap.val.symbol},{cheap.val.split},{charged.val.symbol},{charged.val.split},{pay},{bodyOnly.span 0},{lo},{worst},{raw.length}"

def binary (m n : Nat) := List.replicate m (Token.copy 1 258) ++ List.replicate n (Token.copy 1 257)

end DSelectStudy

def main (args : List String) : IO Unit := do
  IO.println "book,joint,tokens,n258,eligible,payload_leaf,payload_split,wire_leaf,wire_split,min_body,payload_choice_bits,min_bits,max_bits,padded_bytes"
  for exactMode in [false,true] do
    for (m,n) in [(1,0),(1,1),(1,5),(8,31),(512,0)] do
      DSelectStudy.trial "binary" Variant.Examples.missing285
        (by unfold Base Dynamic.CountsOK;decide +kernel) (DSelectStudy.binary m n) exactMode
    DSelectStudy.trial "loss" steep deep_ok.1 (Donor.Test.input 1) exactMode
    DSelectStudy.trial "deep" steep deep_ok.1 (DSelectStudy.binary 2 1) exactMode
    if !exactMode || args.contains "--wide" then
      DSelectStudy.trial "flat" extremal source_ready (DSelectStudy.binary 1 0) exactMode
      DSelectStudy.trial "full" denseSource dense_base (DSelectStudy.binary 1 0) exactMode
