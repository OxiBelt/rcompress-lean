import RCompress.Formats.Zstd.Templates.Schedule.Robust.ConflictingExits

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

open Nested

def main : IO Unit := do
  IO.println "exit,leftMinimum,rightMinimum,leftPaid,rightPaid,worst"
  let l := value (some 239) (prefixJobs++[job left])
  let r := value (some 239) (prefixJobs++[job right])
  for s in none::(List.finRange 241).map some do
    let lhs := 68+value s [job left]
    let rhs := 68+value s [job right]
    let worst := max (lhs-l) (rhs-r)
    unless l == 95 && r == 95 && worst == 14 do throw <| IO.userError "fork"
    IO.println s!"{(s.map Fin.val).getD 241},{l},{r},{lhs},{rhs},{worst}"
