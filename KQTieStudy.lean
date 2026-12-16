import RCompress.Formats.Zstd.Templates.Schedule.LookaheadWitness

open RCompress Zstd Huffman Templates Templates.Schedule

def main : IO Unit := do
  unless frame [Tie.xs,Tie.xs] == Tie.globalFrame && Tie.localFrame.length == 88 &&
      Tie.globalFrame.length == 74 do throw <| IO.userError "lookahead"
  IO.println "start,length,local,planned,withoutInstall,regret"
  for a in ([0,2,5,10,19,32,50,79,122,188,240] : List Origin) do
    let fee := charge none a
    for n in [2*fee+8,2*fee+9,2*fee+10,2*fee+11] do
      let xs := List.replicate (n-1) (UInt8.ofNat a.val) ++ [UInt8.ofNat (a.val+15)]
      let plain := wrap [selectBlock false xs,selectBlock true xs]
      let localWire := if ((plan none a).block false xs).payload.length < n then
        install a xs xs else plain
      let chosen := frame [xs,xs]
      unless chosen.length ≤ localWire.length && localWire.length ≤ chosen.length+fee do
        throw <| IO.userError "pair"
      IO.println s!"{a.val},{n},{localWire.length},{chosen.length},{plain.length},{localWire.length-chosen.length}"
