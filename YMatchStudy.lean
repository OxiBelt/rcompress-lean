import RCompress.Formats.Zstd.Reverse.CommandWitness

open RCompress Zstd Backward Floor

def main : IO Unit := do
  IO.println "commands,output,bits,amount,section,frame"
  for n in [0,1,2,3,4,5,6,7,8,9,15,31,63,125,126,127,128,129,253,254,255] do
    let qs := witness n
    let sectionBytes := Group.pack qs
    unless (Seq.readSection none sectionBytes).map Prod.fst == some qs &&
        sectionBytes.length == leastBytes (n+1) do throw <| IO.userError "section"
    let offer : Group.Offer := ⟨Literals.store [0,1] ++ sectionBytes,⟨swap initial n,none,Group.tables none qs⟩⟩
    let frame := plainHeader.bytes ++ (offer.block true).bytes
    let v := Floor.data n
    for rule in [WindowRule.rfc,.inclusive] do
      unless Zstd.decode (Group.profile rule) v.length frame == some v do
        throw <| IO.userError "distance swap"
    IO.println s!"{n+1},{v.length},{(Zstd.Quotient.tally qs).bits},{Zstd.Quotient.amount (n+1)},{sectionBytes.length},{frame.length}"
