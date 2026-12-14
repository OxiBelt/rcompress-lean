import RCompress.Experiments.ChangeBook
import RCompress.Experiments.AliasEdges

open RCompress Deflate Deflate.Variant Deflate.Variant.Donor
namespace DTradeStudy

def trial (name : String) (b : Dynamic.Books) (base : Base b) : IO Unit := do
  for split in [false,true] do
    let mut eligible := 0
    let mut smallest := 16
    let mut largest := 0
    let mut shortest := 10000
    let mut longest := 0
    for i in [:285] do
      let x := Choice.mk i split
      if ok : Can b x then
        let t := revise base ok
        let some header := Dynamic.write .complete t | throw <| IO.userError "writer"
        let some (decoded,[]) := Dynamic.readHeader .complete header | throw <| IO.userError "reader"
        let word := Variant.standard t 1
        unless decoded.literals == t.literals && decoded.distances == b.distances &&
            ordinary t == allotted b x && t.literals.length == 286 &&
            readItem decoded.ll decoded.dd word == some (some (.copy 1 258),[]) do
          throw <| IO.userError "mass"
        eligible := eligible+1
        smallest := min smallest (ordinary t)
        largest := max largest (ordinary t)
        shortest := min shortest header.length
        longest := max longest header.length
    unless eligible > 0 && (!split || smallest ≤ 9) do throw <| IO.userError "bound"
    IO.println s!"{name},{split},{eligible},{smallest},{largest},{shortest},{longest}"

end DTradeStudy

def main : IO Unit := do
  IO.println "case,split,choices,min_width,max_width,min_header,max_header"
  DTradeStudy.trial "binary" Variant.Examples.missing285 (by unfold Base Dynamic.CountsOK;decide +kernel)
  DTradeStudy.trial "flat" extremal source_ready
  DTradeStudy.trial "deep" steep deep_ok.1
