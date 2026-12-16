import RCompress.Formats.Zstd.Huffman.Reduction.MenuCertificate

open RCompress Zstd Huffman Alternating Reduction

def main : IO Unit := do
  IO.println "method,original_slots,reduced_slots,checked,lower,equal"
  let ps : List Method := [.plain,.normalized ⟨5,[25,7]⟩,.normalized ⟨5,[20,5,0,1,2,2,-1,-1]⟩,
    .normalized ⟨6,[45,2,0,1,7,3,0,2,-1,-1,2]⟩,.normalized ⟨5,[0,25,2,-1,2,-1,-1]⟩]
  for (p,id) in ps.zipIdx do
    let q := project p
    let mut lower := 0
    let mut same := 0
    let slots (x : Method) := match x with | .plain => 0 | .normalized d => d.weights.length
    for (before,after) in (row p).zip (row q) do
      if let some b := before then
        let some a := after | throw <| IO.userError "unavailable"
        unless a ≤ b do throw <| IO.userError "worse"
        if a == b then same := same+1 else lower := lower+1
    IO.println s!"{id},{slots p},{slots q},{lower+same},{lower},{same}"
