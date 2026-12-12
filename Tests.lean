import RCompress

open RCompress

def check (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"failed {label}"

def main : IO Unit := do
  let a : Cost := ⟨10, 4, 2⟩
  let b : Cost := ⟨12, 2, 4⟩
  check "serial composition" (a.thenDo b == ⟨22, 6, 4⟩)
  check "incomparable costs" (decide (¬a.NoWorse b ∧ ¬b.NoWorse a))
  IO.println "cost checks passed"
