import RCompress.Formats.Shared.Search.CheapestMatch

namespace Experiments.LXWinnerStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

open Brotli.Singleton

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "length,rank,shortBaseID,directID,winnerBase,winnerID,shortBytes,directBytes,bestBytes"
  for m in [12,31] do
    let target := List.replicate m (65:UInt8)
    let words : Words := ⟨bases.map (fun n => if n == 4 || n == m then 1 else 0),
      List.replicate 4 65 ++ List.replicate 4 66 ++ target ++ List.replicate m 66⟩
    for rank in [1,7,8,16,24,25,56,128,200,254] do
      let recs : Recipes := ⟨[List.replicate (m-4) 65],
        List.replicate rank ⟨1,1,0⟩ ++ [⟨0,1,0⟩],[]⟩
      let raw := (Shared.File.mk [] ⟨[words],[recs],[⟨0,0⟩],none⟩).put
      let some f := Shared.File.read false raw | throw <| IO.userError "file"
      let books := prepareBooks fewer s f
      let some w := winner 0 books target | throw <| IO.userError "result"
      let short := encode f 4 (2*rank) m
      let first := encode f m 0 m
      let best := encode f w.base w.id m
      unless Length.options books target == [⟨4,2*rank⟩,⟨m,0⟩] &&
          best.length == min short.length first.length do throw <| IO.userError "cost"
      for wire in [short,first,best] do
        unless Shared.decompress s false raw m wire == some target do
          throw <| IO.userError "decode"
      IO.println s!"{m},{rank},{2*rank},0,{w.base},{w.id},{short.length},{first.length},{best.length}"

end Experiments.LXWinnerStudy
