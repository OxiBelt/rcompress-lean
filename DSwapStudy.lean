import RCompress.Experiments.DonorBody
import RCompress.Experiments.AliasEdges

open RCompress LZ Wire Deflate Deflate.Variant Deflate.Variant.Donor

namespace DSwapStudy

def trial (name : String) (b : Dynamic.Books) (base : Base b) (ts : List Token) : IO Unit := do
  let suffix := low 11 159
  let source := shortest b ts
  let codes := baseline b ts
  let m := count258 ts
  let h : Bytes := [65]
  let k := (ts.map Token.size).sum
  let some (out,[]) := expand b.ll b.dd 1 h k source | throw <| IO.userError "history"
  unless tokens b.ll b.dd (ts.length+1) (source++suffix) == some (ts,suffix) &&
      source.length == codes + m * (extension b+5) && histogram ts 285 == m do
    throw <| IO.userError "input"
  let mut visits := 0
  let mut valid := 0
  let mut low := source.length + 16*ts.length + 16
  let mut high := 0
  let mut savings := 0
  let mut worst := 0
  for i in [:285] do
    for split in [false,true] do
      let x := Choice.mk i split
      if ok : Can b x then
        visits := visits+1
        let t := revise base ok
        let wire := body t.ll t.dd ts
        let roundTrip := readBody t.ll t.dd (ts.length+1) (wire++suffix) == some (ts,suffix)
        unless roundTrip == decide (permits ts x) do throw <| IO.userError "donor in use"
        if roundTrip then
          valid := valid+1
          unless wire.length == codes + price b ts x do throw <| IO.userError "prediction"
          if wire.length < low then
            unless expand t.ll t.dd 1 h k (wire++suffix) == some (out,suffix) do
              throw <| IO.userError "message"
            low := wire.length
          high := max high wire.length
          if wire.length < source.length then savings := savings+1
          if wire.length > source.length then worst := worst+1
  unless valid > 0 && (name != "loss" || low == source.length + 2*m) do
    throw <| IO.userError "minimum"
  IO.println s!"{name},{ts.length},{m},{source.length},{low},{high},{visits},{valid},{savings},{worst}"

end DSwapStudy

def main : IO Unit := do
  IO.println "book,tokens,n258,source,minimum,maximum,edits,eligible,shorter,longer"
  for (m,n) in [(0,0),(1,0),(1,1),(1,4),(1,5),(8,0),(8,31),(8,32),(8,33),(32,3)] do
    let ts := List.replicate m (Token.copy 1 258) ++ List.replicate n (Token.copy 1 257)
    DSwapStudy.trial "binary" Variant.Examples.missing285 (by unfold Base Dynamic.CountsOK;decide +kernel) ts
    DSwapStudy.trial "flat" extremal source_ready ts
    DSwapStudy.trial "deep" steep deep_ok.1 ts
  for m in [1,2,4,8] do
    DSwapStudy.trial "loss" steep deep_ok.1 (Donor.Test.input m)
