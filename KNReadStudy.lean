import RCompress.Formats.Deflate.Coupled.NibbleSuccess

open RCompress Deflate.Coupled.Nibble

def main : IO Unit := do
  IO.println "start,even_tests,odd_tests,old_bytes,suffix_length"
  for a in List.finRange 242 do
    let mut even := 0
    let mut odd := 0
    let endBytes := [91,92,93]
    for n in [:32] do
      let xs := (List.range n).map (fun i => restore a ((i*13+3)%15))
      let bs := payloadBytes a xs
      let old := #[7,8,9,10]
      let v := scanInto a n old (bs++endBytes)
      unless v == some (old++xs.toArray,endBytes) do throw <| IO.userError "result"
      if n%2 == 1 then odd := odd+1 else even := even+1
    IO.println s!"{a.val},{even},{odd},4,3"
