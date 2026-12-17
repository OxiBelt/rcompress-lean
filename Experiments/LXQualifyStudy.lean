import RCompress.Formats.Shared.Search.CompiledQuery

namespace Experiments.LXQualifyStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w : Words := ⟨List.replicate 28 1,
    bases.flatMap fun n => List.replicate n 65 ++ List.replicate n 66⟩
  let aff := (List.range' 1 27).map fun k => List.replicate k (65:UInt8)
  let ops : Recipes := ⟨aff,(List.range 28).map fun i => ⟨UInt8.ofNat i,27,0⟩,[]⟩
  let source : Shared.File := ⟨[],[w],[ops],[⟨0,0⟩],none⟩
  let some f := Shared.File.read false source.put | throw <| IO.userError "parse"
  let books := prepareBooks fewer s f
  let some [d] := (f.compile s).order 0 | throw <| IO.userError "order"
  IO.println "target,offers,minimumBase,maximumBase,queries,rankMass"
  for m in [:61] do
    let ys := List.replicate m (65:UInt8)
    let offers := Length.options books ys
    let expected := bases.filterMap fun n => (direct d n ys).map fun i => OptionID.mk n i
    unless offers == expected && offers.length == (bases.filter fun n => n ≤ m && m ≤ n+27).length do
      throw <| IO.userError "options"
    let lengths := offers.map OptionID.base
    IO.println s!"{m},{offers.length},{lengths.min?.getD 0},{lengths.max?.getD 0},{work fewer [d] ys},{(offers.map OptionID.id).sum}"

end Experiments.LXQualifyStudy
