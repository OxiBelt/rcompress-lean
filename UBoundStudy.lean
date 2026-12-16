import RCompress.Formats.Zstd.Reverse.DeferredBound

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "n,case,copies,paid_bits,visits,closure,total,linear_limit"
  for n in [0,1,2,3,4,5,8,16,32,128,512,1024,4096] do
    let inputs := [List.replicate n (Token.lit 0),List.replicate n (.copy 1 3),
      (List.range n).map (fun i => .copy (1+i%2) 4),
      (List.range n).map (fun i => .copy (1+i%3) 5),
      (List.range n).map (fun i => if i%3 == 0 then .lit 1 else .copy (1+i%9) 9)]
    for (ts,id) in inputs.zipIdx do
      let z := report ts
      let close := z.pending.length
      let all := z.visits+close
      unless all ≤ 3*n && close ≤ 3 &&
          z.pending.isEmpty == (Joined.count ts == 0) do throw <| IO.userError "bound"
      IO.println s!"{n},{id},{Joined.count ts},{z.paid},{z.visits},{close},{all},{3*n}"
