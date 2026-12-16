import RCompress.Formats.Zstd.Templates.Schedule.ForwardWitness

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "width,plain,visited,untouched,lowered,improved,fallback"
  for w in [0,1,2,4,8,16] do
    for n in [0,5,10,15,20,32,64] do
      let prior : Profile := ⟨⟨15,[]⟩,fun a => ⟨a.val%21,[]⟩⟩
      let j : Job := ⟨n,10,((List.finRange 241).drop 64).take w⟩
      let next := update prior j 0
      let mut improved := 0
      for a in List.finRange 241 do
        let old := (prior.best (some a)).saved
        let current := (next.best (some a)).saved
        unless old ≤ current && current == max next.common.saved
          (old + if j.allowed.contains a then n-10 else 0) do
          throw <| IO.userError "stale"
        if old < current then improved := improved+1
        if !(active j).contains a && prior.slot a != next.slot a then
          throw <| IO.userError "write"
      IO.println s!"{w},{n},{(active j).length},{241-(active j).length},0,{improved},{next.common.saved}"
