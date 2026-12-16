import RCompress.Formats.Zstd.Reverse.AnchorPrice

open RCompress Zstd Zstd.Seq Backward.Anchor

def words : Nat → List (List Request)
  | 0 => [[]]
  | k+1 =>
    let tails := words k
    [0,1].flatMap fun l => [1,3,4,8,9].flatMap fun d => tails.map (⟨l,d⟩ :: ·)

def main : IO Unit := do
  IO.println "n,words,assignments,predict_valid,exact_bits,plain_exact,total_gap,max_gap"
  for n in [:5] do
    let inputs := words n
    let mut total := 0
    let mut legal := 0
    let mut tight := 0
    let mut high := 0
    let mut debt := 0
    let mut peak := 0
    for qs in inputs do
      let predicted := predict initial qs
      let rows := assignments initial qs
      let prices := rows.map fun z => offsetPrice z.1
      let lo := offsetPrice predicted
      let hi := offsetPrice (plain qs)
      let best := prices.min?.getD hi
      unless !rows.isEmpty && prices.all (fun p => lo ≤ p && p ≤ hi) && prices.contains hi do
        throw <| IO.userError "interval"
      total := total+rows.length
      if rows.any (fun z => z.1 == predicted) then legal := legal+1
      if best == lo then tight := tight+1
      if best == hi then high := high+1
      debt := debt+(best-lo)
      peak := max peak (best-lo)
    IO.println s!"{n},{inputs.length},{total},{legal},{tight},{high},{debt},{peak}"
