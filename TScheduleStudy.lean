import RCompress.Formats.Container.TileSchedule

open RCompress RCompress.Container Tiles

def cuts : Word → List (List Word)
  | [] => [[]]
  | t::ts =>
    (cuts ts).flatMap fun rest =>
      match rest with
      | [] => [[[t]]]
      | x::xs => [[t]::rest,(t::x)::xs]

def main : IO Unit := do
  IO.println "extent,words,ordered_plans,queries,admissible,optimal_ties,last_slack_sum,peak_groups"
  for n in [:15] do
    let family := words n
    let mut candidates := 0
    let mut comparisons := 0
    let mut valid := 0
    let mut tied := 0
    let mut waste := 0
    let mut peak := 0
    for ts in family do
      let all := cuts ts
      unless all.length == 2^(ts.length-1) do throw <| IO.userError "coverage"
      let profiles := all.map fun groups =>
        (groups.length,(groups.map span).foldl max 0)
      candidates := candidates+profiles.length
      for cap in [4,5,6,7,8,9,10,12,16,32,64,101,103] do
        let chosen := Blocks.pack cap ts
        let feasible := profiles.filter (·.2 ≤ cap)
        let best := (feasible.map Prod.fst).min?.getD (n+1)
        let scan := Blocks.scan cap ts
        unless chosen.flatten == ts && chosen.length == best && scan.blocks == best &&
            chosen.all (fun g => 0 < span g && span g ≤ cap) &&
            chosen.length ≤ (n+cap-4)/(cap-3) do throw <| IO.userError "optimum"
        if chosen.length > 0 then waste := waste+(cap-scan.used)
        if (feasible.filter (·.1 == best)).length > 1 then tied := tied+1
        peak := max peak chosen.length
        valid := valid+feasible.length
        comparisons := comparisons+1
    IO.println s!"{n},{family.length},{candidates},{comparisons},{valid},{tied},{waste},{peak}"
