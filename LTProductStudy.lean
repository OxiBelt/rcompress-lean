import RCompress.Formats.Brotli.Scalars.TileReduction

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "masks,work,depth,reverseDepth,capacity,decision"
  for n in [:65] do
    let masks := (List.range n).map fun i =>
      if i%7 == 0 then Mask.low11 ⟨i%2048,by omega⟩ else .low7 ⟨i%128,by omega⟩
    let skew := masks.foldl (fun z x => Mask.Tree.pair z (.leaf x)) .empty
    let rev := masks.foldl (fun z x => Mask.Tree.pair (.leaf x) z) .empty
    unless skew.execute == rev.execute && rev.leaves == masks.reverse &&
        skew.leaves == masks && n ≤ skew.work+1 && n ≤ 2^skew.depth do
      throw <| IO.userError "tree"
    IO.println s!"{n},{skew.work},{skew.depth},{rev.depth},{2^skew.depth},{skew.execute.step}"
