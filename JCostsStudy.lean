import RCompress.Algorithms.Waves.ProbeSavings

open RCompress.LZ.Wave.Joint.Probe Oracle

def main : IO Unit := do
  IO.println "n,positions,distinct,maximum,all_keys"
  for n in [:4] do
    let choices := library n
    let mut total := 0
    let mut worst := 0
    let mut count := 0
    let mut allKeys := 0
    for t in choices do
      for x in Oracle.all n do
        let qs := t.path x
        let distinct := qs.eraseDups
        unless qs.length == distinct.length && qs.length ≤ n+1 &&
            cost 1 1 qs == qs.length && valid x qs do throw <| IO.userError "distinct"
        total := total+qs.length
        worst := max worst qs.length
        count := count+1
        if qs.length == n+1 then allKeys := allKeys+1
    IO.println s!"{n},{count},{total},{worst},{allKeys}"
