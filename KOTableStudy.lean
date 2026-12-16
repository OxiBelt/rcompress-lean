import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow
import RCompress.Formats.Zstd.Huffman.Reduction.RewriteCost

open RCompress Zstd Zstd.FSE Zstd.Huffman Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "log,origin,competitors,smaller,tied,payload_identical"
  let tails := tables 6 4
  for d in [5,6] do
    for a in ([0,1,48,113,240] : List Pairs.Origin) do
      let ws := Pairs.weights a
      let x := if a.val = 0 then 0 else Int.ofNat (2^d-11)
      let y := Int.ofNat (2^d-6-x.natAbs)
      let mut smaller := 0
      let mut identical := 0
      for ps in tails do
        let r := count ps
        let qs := ((List.range (r+1)).map (arrange 6 r)).minOn
          (fun u => (putCounts 6 u).length) (by simp)
        let src : Description := ⟨d,x::y::ps⟩
        let dst : Description := ⟨d,x::y::qs⟩
        let some before := render src ws | throw <| IO.userError "input"
        let some after := render dst ws | throw <| IO.userError "output"
        unless after.length ≤ before.length && readWeights after == some (ws,[]) do
          throw <| IO.userError "saving"
        if after.drop (1+dst.bytes.length) == before.drop (1+src.bytes.length) then
          identical := identical+1
        if after.length < before.length then smaller := smaller+1
      unless identical == tails.length do throw <| IO.userError "changed"
      IO.println s!"{d},{a.val},{tails.length},{smaller},{tails.length-smaller},{identical}"
