import RCompress.Formats.Zstd.Templates.Schedule.Robust.ZeroSaving

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "blocks,tests,tied,nonneutral,coldEmpty"
  for n in [0,1,2,3,7,31] do
    let mut ties := 0
    let mut changed := 0
    for a in List.finRange 241 do
      let js := List.replicate n (job (spike a))
      if value none js == baseline js then
        ties := ties+1
        unless (witness none js none).isEmpty do throw <| IO.userError "fallback"
        if !(withLimit none js 0).marks.isEmpty then changed := changed+1
    IO.println s!"{n},241,{ties},{changed},{ties}"
