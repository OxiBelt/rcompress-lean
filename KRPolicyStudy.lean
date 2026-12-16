import RCompress.Formats.Zstd.Templates.Schedule.Robust.NestedLoss
import RCompress.Formats.Zstd.Templates.Schedule.Robust.PolicyFrame

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "width,horizon,budget,input,batches,oracle,bytes,risk,expansion"
  let word := (Nested.source ++ [costly,midpoint,spike 0,spike 240]).flatten
  for n in [0,1,19,26,38,39,128,131073] do
    for h in [0,1,2,7,21] do
      for b in [0,2,6] do
        for xs in [[],word] do
          let ps := batches h n xs
          let q := Robust.stream b none ps
          let raw := Robust.encode b h n xs
          let opt := (Schedule.encode n xs).length
          let x := 6+baseline (jobs ps.flatten)
          let cuts := ps.length-1
          unless raw.length == 6+q.cost && opt ≤ raw.length && raw.length ≤ opt+q.risk &&
              raw.length ≤ x+min (expansion cuts) (cuts*min b 6) &&
              readSeriesFast (Group.profile .inclusive) xs.length raw == some xs &&
              Zstd.decode (Group.profile .rfc) xs.length raw == some xs do
            throw <| IO.userError "policy"
          IO.println s!"{n},{h},{b},{xs.length},{ps.length},{opt},{raw.length},{q.risk},{raw.length-x}"
