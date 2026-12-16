import RCompress.Formats.Zstd.Reverse.LowerBuilder

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "alphabet,pairs,old_tokens,new_tokens,new_bytes,max_tokens"
  for n in [1,3,4,8,16,32] do
    let fields := Alphabet.fields (List.range' 1 n)
    let mut total := 0
    let mut before := 0
    let mut after := 0
    let mut bytes := 0
    let mut peak := 0
    for x in fields do
      for y in fields do
        let xs := Short.seed x y
        let former := Construct.two 1 x y
        let expected : Need := some ⟨none,x,y⟩
        unless (expand (Backward.compile xs)).fresh == expected &&
            (expand (Backward.compile former)).fresh == expected &&
            xs.length == Backward.Cost.bit x + Backward.Cost.bit y do
          throw <| IO.userError "seed"
        total := total+1
        before := before+former.length
        after := after+xs.length
        bytes := bytes+Backward.Cost.span xs
        peak := max peak xs.length
    IO.println s!"{n},{total},{before},{after},{bytes},{peak}"
