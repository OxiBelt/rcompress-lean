import RCompress.Formats.Gzip.HeaderPacking

open RCompress Wire Gzip.Resume.Language Gzip.Resume.Language.Batch

namespace CPackStudy

def value (n : Nat) (i : Fin n) : Status :=
  if i.val%11 == 2 then none else if i.val%11 == 4 then some none else
    some (some (codebook.unrank ((i.val*15004502711+17)%codebook.count)))

def number (x : Status) := alphabet.rank x

def trial (n : Nat) : IO Unit := do
  let lane := value n
  let data := alphabet.encodeLanes lane
  let w := alphabet.width n
  unless w ≤ 50*n && (n == 0 || (w == 49*n+1)==(n ≤ 117)) do
    throw <| IO.userError "batch width"
  let mut tests := 0
  for i in List.finRange n do
    let (next,unused) := Batch.step data i [31,139,8,6,0,0,0,0]
    let (g,t) := reader.feed (state (lane i)) [31,139,8,6,0,0,0,0]
    unless number (alphabet.inspect data i) == number (lane i) && t == unused &&
        number (alphabet.inspect next i) == number (status g) do
      throw <| IO.userError "addressed lane"
    let replacement := alphabet.patch data i none
    unless (alphabet.inspect replacement i).isNone do throw <| IO.userError "unset"
    for j in List.finRange n do
      if i != j then
        unless number (alphabet.inspect next j) == number (lane j) do
          throw <| IO.userError "cross-lane"
        tests := tests+1
  IO.println s!"{n},{codebook.width n},{w},{50*n-w},{(50*n+63)/64},{(w+63)/64},{tests}"

end CPackStudy

def main : IO Unit := do
  IO.println "lanes,live_bits,all_bits,saved,scalar_words,packed_words,other_lanes"
  for n in [0,1,2,3,4,5,8,9,13,16,32,64,96,116,117,118,119,128,234,256] do
    CPackStudy.trial n
