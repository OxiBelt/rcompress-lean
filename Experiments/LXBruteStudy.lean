import RCompress.Formats.Shared.Search.AllStaticOracle

namespace Experiments.LXBruteStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w : Words := ⟨[1,1] ++ List.replicate 26 0,
    [65,65,65,65,240,0,0,0,65,65,65,65,65,97,98,97,98,97]⟩
  let ops : Recipes := ⟨[[65]], [⟨1,1,0⟩,⟨0,1,0⟩,⟨1,1,1⟩,⟨1,1,22⟩,⟨1,1,6⟩],
    [0,0,0,32768,0]⟩
  let dictionary : Shared.File := ⟨[],[w],[ops],[⟨0,0⟩],none⟩
  let some f := Shared.File.read false dictionary.put | throw <| IO.userError "dictionary"
  let some [d] := (f.compile s).order 0 | throw <| IO.userError "source"
  let index := prepareIndex fewer s f
  let targets := ([4,5].flatMap fun n =>
    (List.range (d.capacity n)).filterMap (d.get n)).eraseDups ++ [[255],[0,1,2]]
  IO.println "case,bytes,hits,spellings,packed,minimum,ties"
  for (out,i) in targets.zipIdx do
    let hits := (Length.Oracle.allIDs s f out).length
    let wires := Length.Oracle.wires s f out
    let chosen := index.write out
    let sizes := wires.map List.length
    let low := sizes.min?
    unless chosen.map List.length == low do throw <| IO.userError "minimum"
    if let some word := chosen then
      unless wires.contains word && Shared.decompress s false f.put out.length word == some out do
        throw <| IO.userError "witness"
    IO.println s!"{i},{out.length},{hits},{wires.length},{sizes.sum},{low.getD 0},{sizes.count (low.getD 0)}"

end Experiments.LXBruteStudy
