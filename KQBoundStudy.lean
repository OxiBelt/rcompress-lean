import RCompress.Formats.Zstd.Templates.Schedule.SavingsLimit

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "states,plain,reuse,considered,work,violations"
  let states : List State := [none,some 0,some 1,some 2,some 48,some 240]
  let live : List Origin := [0,1,2,48,240]
  for p in [:25] do
    for r in [0,10,15,24] do
      let f : Profile := ⟨⟨7,[]⟩,fun a => ⟨7+credit (some a),[]⟩⟩
      let j : Job := ⟨p,r,live⟩
      let next := update f j 0
      for s in states do
        for a in live do
          unless p+(f.best (some a)).saved ≤ r+charge s a+(next.best s).saved do
            throw <| IO.userError "competitor"
      IO.println s!"{states.length},{p},{r},{live.length*states.length},{(active j).length},0"
