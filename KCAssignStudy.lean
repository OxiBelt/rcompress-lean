import RCompress.Formats.Deflate.Coupled.MenuAssignment

open RCompress Deflate Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "budget,entries,original,selected,bound,region_covered"
  for n in [:10] do
    let bs := chain n
    let best := coverage bs
    let upper := min 80 (15*n)
    let count := (List.range 256).countP (credit n)
    unless best == count && best == upper && bs.length ≤ n do
      throw <| IO.userError "frontier"
    IO.println s!"{n},{bs.length},{coverage (menu.take n)},{best},{upper},{best == 80}"
