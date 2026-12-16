import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitPolicy

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "prior,budget,trials,protected,changed,positivePremium"
  for s in ([none,some 0,some 120,some 239,some 240] : List State) do
    for b in [0,1,3,6,14] do
      let mut insured := 0
      let mut changed := 0
      let mut charged := 0
      for a in List.finRange 241 do
        let xs := Nested.intervalChunk a.val (a.val+15) (18+a.val%23)
        let js := [job xs]
        let l := run s js
        let q := withLimit s js b
        let p := compareExits s js l
        let e := exitState s q.marks
        if p.added ≤ b && p.decision.isSome then
          unless e == p.lead && q.cost == terminal s js e do throw <| IO.userError "dominant"
          insured := insured+1
        else
          unless q.marks == witness s js none && q.cost == value s js do
            throw <| IO.userError "neutral"
        if e != s then changed := changed+1
        if q.cost > value s js then charged := charged+1
      IO.println s!"{(s.map Fin.val).getD 241},{b},241,{insured},{changed},{charged}"
