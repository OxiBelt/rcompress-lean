import RCompress.Formats.Shared.Search.ProbeTranspose

namespace Experiments.LXCountStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Length

def run : IO Unit := do
  let ns := List.range' 4 28
  let ws : Words := ⟨List.replicate 28 1,ns.flatMap (fun n =>
    List.replicate n 65 ++ List.replicate n 33)⟩
  let rs := (List.range 23).map fun i => Recipe.mk 0 1 (UInt8.ofNat i)
  let ops : Recipes := ⟨[[65],[33]],rs,List.replicate 23 0⟩
  let d : Dictionary := ⟨ws.expand,ops.expand⟩
  let ready := ns.map fun n => buildAt fewer d n
  let js := jobs d.transforms
  IO.println "target,affixed,classes,chargedLengths,chargedClasses,rowTotal,columnTotal"
  for n in [:36] do
    for affix in [true,false] do
      let out := if affix then [65]++List.replicate n 0++[33] else List.replicate (n+2) 0
      let rows := ready.map fun t => costAt t out
      let cols := js.map fun j => (ns.map fun k => price fewer d out k j).sum
      unless rows.sum == cols.sum && cols.all (· ≤ 1) do throw <| IO.userError "sum"
      let left := (rows.filter (· > 0)).length
      let right := (cols.filter (· > 0)).length
      IO.println s!"{out.length},{affix},{js.length},{left},{right},{rows.sum},{cols.sum}"

end Experiments.LXCountStudy
