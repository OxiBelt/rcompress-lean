import RCompress.Formats.Zstd.Reverse.DeferredTransition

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
  IO.println "alphabet,states,tokens,updates,reversed,terminal"
  for n in [:7] do
    let inputs := samples (List.range' 1 n)
    let tokens := Token.lit 0 :: (List.range' 1 (n+1)).map (fun d => Token.copy d 3)
    let mut count := 0
    let mut rotated := 0
    let mut stop := 0
    for s in inputs do
      for t in tokens do
        let u := Pattern.update t s
        unless decide u.Valid && u.book == (Deferred.next t s.book).1 do
          throw <| IO.userError "commutation"
        if let .three _ _ _ _ _ _ _ true := u then rotated := rotated+1
        if u.book.any (·.last) then stop := stop+1
        count := count+1
    IO.println s!"{n},{inputs.length},{tokens.length},{count},{rotated},{stop}"
