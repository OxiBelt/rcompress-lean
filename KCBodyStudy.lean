import RCompress.Formats.Deflate.Coupled.WidthFloor

open RCompress LZ Deflate Deflate.Learned
def main : IO Unit := do
  IO.println "index,header,body,total,bytes"
  for n in [0,1,2,3,4,7,16,32,64,116,117,127,138,139,192,241,249,250,251,252,253,254,255] do
    let x := UInt8.ofNat n
    let b := trained [.lit x]
    let s := b.bitCount [.lit x]
    let payload := Coupled.usedBits b x
    unless s ≥ 92 && (s != 92 || (payload == 2 && b.fields.length == 87)) &&
        payload == 2 && s == 3+b.fields.length+payload do throw <| IO.userError "floor"
    IO.println s!"{n},{b.fields.length},{payload},{s},{(b.raw [.lit x]).length}"
