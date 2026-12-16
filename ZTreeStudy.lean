import RCompress.Formats.Zstd.Joint.AdaptiveLower

open RCompress Zstd.Joined.Stored.Compact.Layout.Adaptive
open RCompress.Zstd.Joined.Stored.Compact.Layout.SIMD

def main : IO Unit := do
  IO.println "lanes,rounds,work,trim_leaves,distinct,capacity,six_correct"
  for k in [1,2,3] do
    for d in [:4] do
      for m in [:6] do
        let t := Tree.trim k d m Tree.witness
        let outs := (List.range 6).map t.run
        let possible := capacity (Optimal.plan k 5 d m)
        let good := outs == List.range 6
        unless t.leaves.length ≤ possible && outs.all t.leaves.contains &&
            good == decide (k ≥ 2 ∧ d ≥ 2 ∧ m ≥ 3) do
          throw <| IO.userError "adaptive"
        IO.println s!"{k},{d},{m},{t.leaves.length},{outs.eraseDups.length},{possible},{good}"
