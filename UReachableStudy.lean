import RCompress.Formats.Zstd.Reverse.AnchorAdjacency
import RCompress.Formats.Zstd.Reverse.DeferredWitness

open RCompress LZ Zstd Backward Backward.Deferred

def samples (ds : List Nat) : List Pattern := Id.run do
  let mut result := [Pattern.nil]
  let bits := [false,true]
  for a in ds do
    for x in bits do
      for t in bits do
        result := .one a x t :: result
        for b in ds do
          if a == b then continue
          for y in bits do
            result := .two a b x y t :: result
            for c in ds do
              if a == c || b == c then continue
              for z in bits do
                for f in bits do
                  result := .three a b c x y z t f :: result
  return result

def main : IO Unit := do
  IO.println "alphabet,states,longest,normal,terminal_unset,restored"
  for n in [:8] do
    let forms := samples (List.range' 1 n)
    let mut top := 0
    let mut normal := 0
    let mut openCount := 0
    let mut equal := 0
    for s in forms do
      let ts := s.witness
      top := max top ts.length
      if Anchor.normal ts then normal := normal+1
      if !s.book.isEmpty && !s.book.any (·.last) then openCount := openCount+1
      if Deferred.pending ts == s.book then equal := equal+1
    unless normal == forms.length && equal == forms.length && top ≤ 9 do
      throw <| IO.userError "witness"
    IO.println s!"{n},{forms.length},{top},{normal},{openCount},{equal}"
