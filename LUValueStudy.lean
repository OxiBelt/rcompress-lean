import RCompress.Formats.Brotli.Reference.ReferenceMinimum

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "distance,word,alternatives,minimum,charged,ties"
  for d in [1,4,16,17,48,49,112,113,144,145,67108860,67108861,536870992,ordinaryMax,
      ordinaryMax+1,2^31,2^62,addressMax] do
    let modes := [false,true].flatMap fun l =>
      (Singleton.enumerate l d).map fun (cfg,i) =>
        Choice.mk (if l then extendedWindow else normalWindow) cfg i
    for n in [4,9,10,13,14,21,22,31] do
      let sizes := modes.map fun c => (c.write n n).length
      let best := (Singleton.choose d).write n n
      unless sizes.min? == some best.length && best.length == bytePrice n d do
        throw <| IO.userError "price"
      IO.println s!"{d},{n},{modes.length},{sizes.min?.getD 0},{best.length},{sizes.count best.length}"
