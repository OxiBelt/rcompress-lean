import RCompress.Formats.Zstd.Reverse.DeferredAccount

open RCompress LZ Zstd Backward Backward.Deferred

def sample (seed n : Nat) : List Token :=
  (List.range n).map fun i =>
    let v := (i*seed+i*i+11)%13
    if v < 3 then .lit (UInt8.ofNat v) else .copy (1+(v*seed)%131071) (3+i%12)

def main : IO Unit := do
  IO.println "n,leading,paths,matched,paid,remaining,final"
  for n in [0,1,2,3,4,8,15,64,128,255,1024] do
    for l in [0,1,32] do
      let mut count := 0
      let mut spent := 0
      let mut remaining := 0
      for r in [initial,⟨1,1,1⟩,⟨17,4,17⟩] do
        for seed in [1,2,3,4,7,9,15,61,99,255,512,131070] do
          let ts := sample seed n
          let q := report ts
          let predicted := Anchor.predict r (asks l ts)
          let billed := due q.pending r l
          unless q.paid + billed == Seq.offsetPrice predicted &&
              (q.pending.length ≤ 3) do throw <| IO.userError "price"
          count := count+1
          spent := spent+q.paid
          remaining := remaining+billed
      IO.println s!"{n},{l},36,{count},{spent},{remaining},{spent+remaining}"
