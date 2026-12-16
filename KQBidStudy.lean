import RCompress.Formats.Zstd.Templates.Schedule.NewTree

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "prior,activation,raw,reuse,positive,net,proposed"
  let empty : Profile := ⟨{},fun _ => {}⟩
  for a in ([0,11,48,91,114,240] : List Origin) do
    for price in [0:32] do
      let j : Job := ⟨price,10,[a]⟩
      let after := buy empty j 0 a
      unless after.saved == price-(10+charge none a) do throw <| IO.userError "overhead"
      IO.println s!"{a.val},{charge none a},{price},10,{(active j).length},{after.saved},{after.marks.length}"
