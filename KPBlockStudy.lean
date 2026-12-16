import RCompress.Formats.Zstd.Templates.BlockDecode

open RCompress Zstd Huffman Templates
def main : IO Unit := do
  IO.println "parser,request,parts,compressed,regenerated,tree,short_rejected"
  for (src,id) in [Group.identity,Group.greedy 128 6].zipIdx do
    let xs := (List.range 511).map (fun i => UInt8.ofNat (65+(i*i+i/7)%16))
    for n in [16,31,32,64,127,128,256,511] do
      let blocks := Group.blocks (Group.withTrees (fast plain) src) n xs
      let out := loop (Group.ctx .rfc) noTracks [] 511 blocks
      let some (ys,s) := out | throw <| IO.userError "loop"
      unless ys == xs && (loop (Group.ctx .rfc) noTracks [] 510 blocks).isNone do
        throw <| IO.userError "budget"
      let coded := blocks.countP (fun b => b.kind == 2)
      IO.println s!"{id},{n},{blocks.length},{coded},{ys.length},{s.tree.isSome},true"
