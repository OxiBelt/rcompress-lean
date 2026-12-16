import RCompress.Formats.Zstd.Reverse.OffsetTradeWitness
import RCompress.Formats.Zstd.Reverse.MergeAmbiguity
import RCompress.Formats.Zstd.Reverse.DeferredPlanner

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  let data := [[],Floor.Ten.source,Post.Gap.source,Fuse.Tie.source,
    (List.range 13).map fun i => UInt8.ofNat (i%4)]
  let bases : List Repeats := [initial,⟨4,1,8⟩,⟨1,2,3⟩,⟨1,2,1⟩,⟨5,2,5⟩,⟨7,1,2⟩]
  IO.println "case,n,width,histories,root,fine_total,price_lists,builds_saved"
  for (v,id) in data.zipIdx do
    for w in [3,8] do
      let r : Joined.Request := ⟨v,11,3,w,8⟩
      let root := Bank.prepare r
      let fresh := bases.map (fun b => Deferred.solve ⟨r,b⟩)
      let result := Bank.solveMany r bases
      unless fresh == result && (Bank.solveMany r []).isEmpty do throw <| IO.userError "bank"
      let prices := result.map fun xs => xs.map (·.price)
      let rows := (prices.map List.length).sum
      IO.println s!"{id},{v.length},{w},{bases.length},{root.length},{rows},{prices.eraseDups.length},{bases.length-1}"
