import RCompress.Formats.Zstd.Reverse.AnchorAttainment

open RCompress Zstd Zstd.Seq Backward.Anchor

def words : Nat → List (List Request)
  | 0 => [[]]
  | k+1 =>
    let tails := words k
    [0,1].flatMap fun l => [1,2,3,4].flatMap fun d => tails.map (⟨l,d⟩ :: ·)

def main : IO Unit := do
  IO.println "case,n,words,certified,obstructions,one_bit_gap,attaining_traces"
  for (r,id) in [initial,⟨2,2,3⟩,⟨3,1,3⟩,⟨2,1,1⟩,⟨1,1,1⟩].zipIdx do
    for n in [:5] do
      let inputs := words n
      let mut kept := 0
      let mut gap := 0
      let mut optima := 0
      for qs in inputs do
        let rows := assignments r qs
        let quote := offsetPrice (predict r qs)
        let opts := rows.filter fun (vs,_) => offsetPrice vs == quote
        let best := (rows.map fun z => offsetPrice z.1).min?.getD 0
        let run := fast r qs
        unless run.isSome == (best == quote) && best ≥ quote &&
            opts.all (fun z => z.2 == anchor r qs) do throw <| IO.userError "attainment"
        optima := optima+opts.length
        if best == quote+1 then gap := gap+1
        if let some vs := run then
          unless opts.contains (vs,anchor r qs) do throw <| IO.userError "assignment"
          kept := kept+1
      IO.println s!"{id},{n},{inputs.length},{kept},{inputs.length-kept},{gap},{optima}"
