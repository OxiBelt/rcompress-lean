import RCompress.Formats.Zlib.Preset.AnswerReduction

namespace Experiments.NCFoldStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "slots,streams,conflict,forwardCalls,reverseCalls,exhaustive"
  let items : Array (Option Bytes) := #[none,some [],some [1],some [2]]
  for n in [:9] do
    let mut conflict := 0
    let mut first := 0
    let mut last := 0
    let count := fun (xs : List (Option Bytes)) => Id.run do
      let mut a := Answer.absent
      let mut k := 0
      for value in xs do
        if a == .ambiguous then break
        a := a.add value
        k := k+1
      return k
    for k in [:4^n] do
      let xs := (List.range n).map fun i => (items[k/4^i%4]?).getD none
      let s := Catalogue.solve id xs
      unless s == Catalogue.solve id xs.reverse && s == xs.foldl Answer.add .absent do
        throw <| IO.userError "reduction"
      if s == .ambiguous then conflict := conflict+1
      first := first + count xs
      last := last + count xs.reverse
    IO.println s!"{n},{4^n},{conflict},{first},{last},{4^n*n}"

end Experiments.NCFoldStudy
