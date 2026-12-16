import RCompress.Formats.Brotli.Scalars.ScalarRelation

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "size,modulus,wrapped,unchanged,trials"
  for word in ([[0],[127],[192,255],[223,191],[239,15,191],[247,191,255,63],
      [255],[240,65,128],[173,192],[]] : List Bytes) do
    let mut wrapped := 0
    let mut same := 0
    let m := modulus word
    for i in [:65536] do
      let v := move i word
      let w := move (m-i%m) v
      unless (image v).shape == (image word).shape && w == word &&
          move 11 v == move (i+11) word do throw <| IO.userError "composition"
      if v == word then same := same+1
      if i+(image word).value ≥ m then wrapped := wrapped+1
    IO.println s!"{word.length},{m},{wrapped},{same},65536"
