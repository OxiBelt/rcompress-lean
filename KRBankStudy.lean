import RCompress.Formats.Zstd.Templates.Schedule.Robust.TwoStepPotential

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  let cs := 0::List.range' 5 10
  IO.println "priorCuts,states,checks,tight,excludedInitialFailures,maxReserve"
  for i in [:40] do
    let mut tests := 0
    let mut hits := 0
    let mut failures := 0
    let mut hi := 0
    for p in cs do
      hi := max hi (reserve i p)
      for q in cs do
        if p != 0 && q == 0 then continue
        for k in [0:16] do
          let ok := k < 7 || (k == 7 && p == q) || 2*k+p < 14+q
          if !ok then continue
          let lhs := reserve i p+k
          let rhs := 7+reserve (i+1) q
          if i == 0 && p != 0 then
            if rhs < lhs then failures := failures+1
          else
            unless lhs ≤ rhs do throw <| IO.userError "potential"
            if lhs == rhs then hits := hits+1
            tests := tests+1
    IO.println s!"{i},{cs.length},{tests},{hits},{failures},{hi}"
