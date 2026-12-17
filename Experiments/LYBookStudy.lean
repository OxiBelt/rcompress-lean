import RCompress.Formats.Shared.Search.Share.PreparedRefinement

namespace Experiments.LYBookStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let ws : Words := ⟨1::List.replicate 27 0,[97,98,99,100,240,0,0,0]⟩
  let op : Recipes := ⟨[[33],[46]],[⟨0,1,22⟩,⟨1,0,22⟩,⟨2,2,22⟩,⟨0,0,22⟩],
    [32768,1,65535,0]⟩
  let f : Shared.File := ⟨[],[ws],[op],[⟨0,0⟩],some (List.replicate 64 0)⟩
  let d : Dictionary := ⟨ws.expand,op.expand⟩
  let choices := [Share.static .scan,Share.static .post,Share.static .project,smaller]
  let raw := f.writeWith [128,128,0]
  let targets := (List.range (d.capacity 4)).filterMap (d.get 4) ++ [[],[255]]
  IO.println "target,bytes,alternatives,minimum,strategies,rejectedTrailing"
  for (out,i) in targets.zipIdx do
    let alternatives := Length.Oracle.wires s f out
    let cost := (alternatives.map List.length).min?
    for a in choices do
      let w := Share.write a s false raw out
      unless w.map List.length == cost && (Share.write a s false (raw++[0]) out).isNone do
        throw <| IO.userError "index"
      if let some word := w then
        unless alternatives.contains word && Shared.decompress s false raw out.length word == some out do
          throw <| IO.userError "payload"
    IO.println s!"{i},{out.length},{alternatives.length},{cost.getD 0},{choices.length},true"

end Experiments.LYBookStudy
