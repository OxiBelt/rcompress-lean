import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.ReadOnlyRows
import RCompress.Formats.Brotli.Snapshots.Pages.PermutedBook
import RCompress.Formats.Brotli.Snapshots.Pages.EndpointPair

namespace Experiments.MLTogetherStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  IO.println "base,period,words,headers,indexBytes,dataBytes,checks"
  for n in [4:25] do
    let vs := Palette.labels .flat (Palette.batch w 2048 n)
    let sorted := Page.rearrange vs vs.eraseDups .frequent
    let labels := Palette.ranks sorted vs
    for u in [1,2,4,8,16,32,64,128] do
      let idx := Ends.build u labels
      let fields := Page.amount (8*u) labels.length
      for i in [:fields] do
        unless idx.readHeader i == idx.combined i do throw <| IO.userError "header"
      let ref := labels.toArray
      for i in [:labels.length+2] do
        unless idx.lookup i == ref[i]? && idx.lookup i == idx.get i do
          throw <| IO.userError "field"
      IO.println s!"{n},{8*u},{vs.length},{fields},{idx.index.bytes.size},{idx.data.size},{vs.length+2}"

end Experiments.MLTogetherStudy
