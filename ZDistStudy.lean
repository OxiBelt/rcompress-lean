import RCompress.Formats.Zstd.Joint.HeaderDistinction

open RCompress Zstd Zstd.Joined.Stored

def main : IO Unit := do
  IO.println "stair,limit,tested_adjacent,currently_equal,late_changes,saturated"
  let cases := [literalStair false,literalStair true,sequenceStair]
  for (s,k) in cases.zipIdx do
    let mut ties := 0
    let mut late := 0
    for n in [:s.cut] do
      let p := s.cut-1-n
      unless s.pay (n+p) < s.pay (n+1+p) &&
          s.pay (n+s.cut) == s.pay (n+1+s.cut) &&
          s.key n != s.key (n+1) do throw <| IO.userError "distinguishable"
      if s.pay n == s.pay (n+1) then ties := ties+1
      if p > 1024 then late := late+1
    let mut settled := 0
    for d in [:513] do
      unless s.pay (s.cut+d) == s.pay s.cut &&
          s.key (s.cut+d) == s.key s.cut do throw <| IO.userError "plateau"
      settled := settled+1
    IO.println s!"{k},{s.cut},{s.cut},{ties},{late},{settled}"
