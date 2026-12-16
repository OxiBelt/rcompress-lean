import RCompress.Formats.Zstd.Huffman.Reduction.StaticAdmission

open RCompress Zstd Zstd.FSE Zstd.Huffman Zstd.Huffman.Alternating Zstd.Huffman.Reduction
def main : IO Unit := do
  IO.println "origin,first_zero,active,direct,methods"
  let prefixChoices : List Description := [⟨5,[31,1]⟩,⟨5,[31,-1]⟩,⟨5,[0,30,2]⟩,⟨5,[32]⟩,
    ⟨5,[20,8,0,-1,3]⟩,⟨6,[1,63]⟩,⟨6,[63,1]⟩,⟨6,[0,63,-1]⟩]
  for a in List.finRange 241 do
    let ws := Pairs.weights a
    let mut live := 0
    for d in prefixChoices do
      let compact := decide (admits d) && (a.val == 0 || massAt d.weights 0 > 0)
      unless compact == decide (Eligible d ws) do throw <| IO.userError "eligibility"
      if compact then live := live+1
    IO.println s!"{a.val},{a.val != 0},{live},{decide (FitsDirect ws)},{prefixChoices.length}"
