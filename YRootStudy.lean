import RCompress.Formats.Zstd.Reverse.FixedRepeatCover

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "first,second,third,literals,cover,accepted,history_total"
  let catalog := Alphabet.menu (List.range' 1 8)
  for r in [Zstd.initial,⟨4,1,8⟩,⟨3,4,2⟩,⟨7,7,7⟩,⟨1,1,1⟩,⟨5,2,2⟩] do
    for n in [0,1,32] do
      let cs := Backward.Fixed.candidates n r
      let found := catalog.filter fun p => decide ((expand (some p)).Holds n r)
      unless found.all cs.contains && cs.length ≤ 20 && cs.eraseDups.length == cs.length do
        throw <| IO.userError "fixed"
      IO.println s!"{r.first},{r.second},{r.third},{n},{cs.length},{found.length},{catalog.length}"
