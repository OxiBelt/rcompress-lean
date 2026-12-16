import RCompress.Formats.Deflate.Coupled.WindowFrontier

open RCompress Deflate Deflate.Coupled Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "symbol,length,stored,fixed,paired,wins_fixed,wins_stored"
  for x in ([0,1,15,48,96,103,140,143,144,151,190,230,241,255] : List UInt8) do
    for n in [:41] do
      let xs := List.replicate n x
      let some a := choose xs | throw <| IO.userError "miss"
      let paired := (Nibble.store a xs).size
      let baseline := (Nibble.fixed xs).length
      let stored := (Deflate.store xs).length
      unless suggested xs == some paired && baseline == fixedBytes xs &&
          (n > 14 || baseline < paired) && (n < 25 || paired < baseline) &&
          (n < 19 || paired < stored) do throw <| IO.userError "threshold"
      IO.println s!"{x.toNat},{n},{stored},{baseline},{paired},{decide (paired < baseline)},{decide (paired < stored)}"
