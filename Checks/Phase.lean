import Checks.Common

namespace Checks
open RCompress Zstd Huffman
open RCompress.Zstd.FSE.Sparse

def phasePruning : IO Unit := do
  let mut verified := 0
  let residues := List.range 8
  for a in [:12] do
    for b in [:12] do
      let first : Label := ⟨[],0,0,a,b⟩
      for c in [:12] do
        for d in [:12] do
          let second : Label := ⟨[],0,0,c,d⟩
          let all := residues.all fun h => residues.all fun t =>
            aligned h t a b ≤ aligned h t c d
          verify "all continuations" (decide (better first second) == all)
          verified := verified+1
  let group := Frontier.search 6 4 4 (Witness.events.drop 4)
  let actual := group.filter (fun a => a.total == 38 && a.run == 0)
  verify "reachable antichain" (actual.length == 8 &&
    (actual.map (·.head)).mergeSort == List.range' 25 8)
  for i in [:8] do
    let tooBig := describe 6 ([2,4,4,5] ++ Witness.tags i)
    verify "normalized but not encodable" ((compressedWeights tooBig Witness.stream).isNone)
    let desc := describe 6 ([4,2,4,5] ++ Witness.tags i)
    let some bytes := compressedWeights desc Witness.stream | throw <| IO.userError "witness wire"
    verify "witness readback" (readWeights bytes == some (Witness.stream,[]))
  for ws in [Witness.stream,Dyadic.hard,List.replicate 255 1,[1],[1,1,1]] do
    let p := Frontier.send ws
    verify "frontier result" (p.length == (send true ws).length && readWeights p == some (ws,[]))
  let xs := (List.range 1024).map fun i => UInt8.ofNat ((i*i+89)%131)
  let a := Group.frame (Group.withTrees Frontier.scheme Group.identity) 256 xs
  let b := Group.frame (Group.withTrees (scheme true) Group.identity) 256 xs
  verify "frontier tree continuity" (a.length == b.length && Zstd.decode http xs.length a == some xs)
  IO.println s!"{verified} phase comparisons, eight-way nondominance and optimized frames passed"

end Checks
