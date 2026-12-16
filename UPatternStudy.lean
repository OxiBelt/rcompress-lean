import RCompress.Formats.Zstd.Reverse.DeferredBank

open RCompress Zstd Backward Backward.Deferred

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
  IO.println "alphabet,patterns,empty,one,two,three"
  for d in [:9] do
    let xs := samples (List.range' 1 d)
    let mut sizes : Array Nat := #[0,0,0,0]
    for s in xs do
      unless decide s.Valid && Pattern.read s.book == s &&
          s.book.map Entry.target == s.targets do throw <| IO.userError "pattern"
      sizes := sizes.modify s.book.length (·+1)
    let values := String.intercalate "," (sizes.toList.map toString)
    IO.println s!"{d},{xs.length},{values}"
