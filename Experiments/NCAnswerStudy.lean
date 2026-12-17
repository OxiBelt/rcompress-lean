import RCompress.Formats.Zlib.Preset.DistinctAnswers

namespace Experiments.NCAnswerStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "length,lists,none,one,several"
  let items : List (Option Bytes) := [none,some [],some [1],some [2]]
  for n in [:9] do
    let mut absent := 0
    let mut one := 0
    let mut conflict := 0
    for k in [:4^n] do
      let xs := (List.range n).map fun j => (items[k/4^j%4]?).getD none
      let a := xs.foldl Answer.add Answer.absent
      let unique := (xs.filterMap id).eraseDups
      let ref := match unique with
        | [] => Answer.absent
        | [x] => Answer.single x
        | _ => Answer.ambiguous
      unless a == ref do throw <| IO.userError "result"
      match a with
      | .absent => absent := absent+1
      | .single _ => one := one+1
      | .ambiguous => conflict := conflict+1
    IO.println s!"{n},{4^n},{absent},{one},{conflict}"

end Experiments.NCAnswerStudy
