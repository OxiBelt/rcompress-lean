import RCompress.Formats.Zstd.Reverse.OffsetPreimage

open RCompress LZ Zstd Backward

namespace YReachableStudy

def steps (ds : List Nat) (keys : List Packed) :=
  let actions : List Tagged := (Token.lit 1,0) :: ds.flatMap fun d =>
    [1,2,3,d+3].map fun v => (Token.copy d 3,v)
  (keys.flatMap fun x => actions.map fun (t,v) => Backward.advance t v x).filter Option.isSome

end YReachableStudy

def main : IO Unit := do
  IO.println "alphabet,tokens,found,predicted,missing"
  for ds in [[1],[1,2],[1,4,8],[1,2,3,4]] do
    let all : List Packed := (Alphabet.menu ds).map some
    let mut keys := [openKey]
    for k in [:7] do
      unless keys.all all.contains do throw <| IO.userError "upper bound"
      if k == 6 && keys.length != all.length then throw <| IO.userError "not reached"
      IO.println s!"{ds.length},{k},{keys.length},{all.length},{all.length-keys.length}"
      keys := (keys ++ YReachableStudy.steps ds keys).eraseDups
