import RCompress.Formats.Zstd.Reverse.DemandOrder

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "domain,patterns,pairs,complete,one_only,strict,prior_checks"
  for n in [3,4,5] do
    let values := List.range n
    let fields := none :: values.map some
    let data : List Need := none :: (fields.flatMap fun x =>
      fields.flatMap fun y => fields.map fun z => some ⟨x,y,z⟩)
    let histories : List Repeats := values.flatMap fun x =>
      values.flatMap fun y => values.map fun z => ⟨x,y,z⟩
    let mut good := 0
    let mut one := 0
    let mut strict := 0
    let mut checks := 0
    for x in data do
      for y in data do
        let ok := Backward.test x y
        let oracle := histories.all fun r => decide (accepts y r → accepts x r)
        unless ok == oracle do throw <| IO.userError "inclusion"
        if ok then
          good := good+1
          if x != y then strict := strict+1
          for l in [:2] do
            for v in [1,2,3,4] do
              unless Backward.test (pull l 1 v x) (pull l 1 v y) do
                throw <| IO.userError "preimage"
              checks := checks+1
        else if let some q := y then
          if accepts x (q.fill 1) then one := one+1
    IO.println s!"{n},{data.length},{data.length^2},{good},{one},{strict},{checks}"
