import RCompress.Formats.Zstd.Templates.Schedule.Robust.CappedMetrics

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def label (k : Option Nat) := (k.map toString).getD "local"

def main : IO Unit := do
  IO.println "width,horizon,cap,bytes,peak,stores,checks"
  let xs := (List.replicate 24 Tie.xs).flatten
  for w in [19,38,57,76,114,152,304,912] do
    for h in [1,2,4,8,17,32,64] do
      for p in ([none,some 0,some 3,some 6] : List (Option Nat)) do
        let m := metric w h p xs
        let v := code w h p xs
        unless v.length == m.bytes && m.retained ≤ w*h &&
            readSeriesFast (Group.profile .rfc) xs.length v == some xs do throw <| IO.userError "data"
        IO.println s!"{w},{h},{label p},{m.bytes},{m.retained},{m.writes},{m.probes}"
