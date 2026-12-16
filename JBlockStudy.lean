import RCompress.Formats.Deflate.Learned.DistanceWitness
import RCompress.Formats.Deflate.Learned.LearnedBlock

open RCompress LZ Deflate Deflate.Learned

def main : IO Unit := do
  IO.println "case,literals,copies,book,header,body,packed,suffix"
  let paths := [[],[Token.lit 7],[.lit 3,.copy 1 3],
    [Token.lit 5,.lit 9,.copy 2 258,.copy 66 9]]
  let extreme : Model := ⟨Extreme.book,_,Extreme.header⟩
  for (ts,i) in paths.zipIdx do
    let some v := LZ.decode Deflate.limits [] ts | throw <| IO.userError "path"
    for (b,id) in [(trained ts,"trained"),(Learned.dense,"dense"),(extreme,"wide")] do
      let bytes := b.raw ts
      let rest : Bytes := [9,3,7,103]
      let bill := (b.payload ts).length
      unless bytes.length == (3+b.fields.length+bill+7)/8 && inflate v.length bytes == some v &&
          readStream .complete 32768 [] v.length (bytes++rest) == some (v,rest) do
        throw <| IO.userError "stream"
      let copies := ts.countP fun t => match t with | .lit _ => false | .copy .. => true
      IO.println s!"{i},{ts.length-copies},{copies},{id},{b.fields.length},{bill},{bytes.length},{rest.length}"
