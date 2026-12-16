import RCompress.Formats.Zstd.Reverse.DemandMinimum

open RCompress LZ Zstd Backward

namespace YMinimumStudy

def all : Nat → List (List Tagged)
  | 0 => [[]]
  | n+1 =>
    let moves : List Tagged := (.lit 0,0)::([1,2,4].flatMap fun d =>
      [1,2,3,d+3].map (fun v => (.copy d 3,v)))
    (all n).flatMap fun xs => moves.map (·::xs)

end YMinimumStudy

def main : IO Unit := do
  IO.println "depth,paths,live,sharp_copy,sharp_tokens,sharp_span,simultaneous"
  for d in [:5] do
    let paths := YMinimumStudy.all d
    let mut live := 0
    let mut a := 0
    let mut b := 0
    let mut c := 0
    let mut all := 0
    for ts in paths do
      let some (q,k) := Backward.compile ts | continue
      live := live+1
      let x := Cost.slots q
      let y := Cost.tokens q k
      let z := Cost.bytes q k
      unless x ≤ Cost.copies ts && y ≤ ts.length && z ≤ Cost.span ts do
        throw <| IO.userError "lower"
      if x == Cost.copies ts then a := a+1
      if y == ts.length then b := b+1
      if z == Cost.span ts then c := c+1
      if x == Cost.copies ts && y == ts.length && z == Cost.span ts then all := all+1
    IO.println s!"{d},{paths.length},{live},{a},{b},{c},{all}"
