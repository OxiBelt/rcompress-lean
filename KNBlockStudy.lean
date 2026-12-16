import RCompress.Formats.Deflate.Coupled.NibbleBody

open RCompress LZ Deflate Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "origin,length,overhead,payload,total,aligned"
  for a in ([0,1,2,5,20,48,127,210,241] : List Window) do
    for n in [0,1,2,3,7,8,15,16,31,32,63,64,129,256,257,258,259] do
      let xs := (List.range n).map (fun i => restore a ((7*i+i/13)%15))
      let actual := Deflate.Coupled.Nibble.encode a xs
      let reference := (model a).raw (xs.map Token.lit)
      unless actual == reference && actual.length == (tier a).bytes+n/2+1 &&
          inflate n actual == some xs do throw <| IO.userError "packing"
      IO.println s!"{a.val},{n},{(tier a).bytes},{n/2+1},{actual.length},true"
