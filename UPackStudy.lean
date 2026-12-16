import RCompress.Formats.Zstd.Reverse.DeferredPack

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
  IO.println "cap,patterns,code_space,used,minimum,maximum"
  for d in [:8] do
    let all := samples (List.range' 1 d)
    let mut used : Std.HashSet Nat := ∅
    let mut low := space d
    let mut hi := 0
    for s in all do
      let i := code d s
      unless i < space d && Deferred.recover d i == s && !used.contains i do
        throw <| IO.userError "inverse"
      used := used.insert i
      low := min low i
      hi := max hi i
    IO.println s!"{d},{all.length},{space d},{used.size},{low},{hi}"
