import RCompress.Formats.Zstd.Reverse.DeferredTerminal

open RCompress LZ Zstd Backward Backward.Deferred

def main : IO Unit := do
  IO.println "code,value,terminal,regular,last_shift,probes,smallest_remainder"
  for k in [2:18] do
    let v := 2^k
    let d := v-3
    let direct := Anchor.charge true v
    let regular := Anchor.charge false v
    let mut probes := 0
    let mut least := 1000
    for n in [3,4,33,34,67,130,259,131072] do
      let t := Token.copy d n
      for tail in [[],[.lit 4],[.copy 1 3],[.lit 1,.copy 1 4]] do
        let paid := billed (Deferred.pending tail).isEmpty t
        let charged := (Joined.move (Joined.account tail).1 t).2
        unless paid ≤ charged && explicitCost (t::tail) == paid + explicitCost tail do
          throw <| IO.userError "explicit"
        probes := probes+1
        least := min least (charged-paid)
    IO.println s!"{k},{v},{direct},{regular},{regular-direct},{probes},{least}"
