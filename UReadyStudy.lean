import RCompress.Formats.Zstd.Reverse.DeferredAlphabet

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
  IO.println "cap,patterns,normal,embedded,peak_output,peak_block"
  for n in [:7] do
    let forms := samples (List.range' 1 n)
    let mut count := 0
    let mut peak := 0
    let history := List.replicate n (0 : UInt8)
    for p in forms do
      let ts := p.witness
      let full := history.map Token.lit ++ ts
      let out := List.replicate (Pattern.bytes ts) (0 : UInt8)
      unless LZ.decode Group.limits history ts == some out &&
          LZ.decode Group.limits [] full == some (history++out) &&
          p.book == Deferred.pending ts && Anchor.normal ts do
        throw <| IO.userError "admissible"
      peak := max peak out.length
      count := count+1
    IO.println s!"{n},{forms.length},{count},{count},{peak},{peak+n}"
