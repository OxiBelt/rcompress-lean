import RCompress.Formats.Zstd.Reverse.RepeatRequirement

open RCompress Zstd Zstd.Backward

def main : IO Unit := do
  IO.println "domain,bound_slots,patterns,histories,accepted,models"
  for m in [1,2,3,5,8] do
    let choices := none :: (List.range m).map some
    for fixed in [:4] do
      let mut patterns := 0
      let mut hits := 0
      let mut models := 0
      for a in choices do
        for b in choices do
          for c in choices do
            if (List.filterMap id [a,b,c]).length != fixed then continue
            let q : Cube := ⟨a,b,c⟩
            patterns := patterns+1
            let mut n := 0
            for x in [:m] do
              for y in [:m] do
                for z in [:m] do
                  if q.Holds ⟨x,y,z⟩ then n := n+1
            unless n == m^(3-fixed) do throw <| IO.userError "dimension"
            hits := hits+n
            for d in [:m] do
              unless q.Holds (q.fill d) do throw <| IO.userError "fill"
              models := models+1
      IO.println s!"{m},{fixed},{patterns},{m^3},{hits},{models}"
