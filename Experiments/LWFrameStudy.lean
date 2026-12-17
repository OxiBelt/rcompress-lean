import RCompress.Formats.Shared.Search.AffixSplit

namespace Experiments.LWFrameStudy

open RCompress Brotli Shared Shared.Search

def words (n : Nat) : List Bytes :=
  (List.range (2^n)).map fun i => (List.range n).map fun j => UInt8.ofNat (i/2^j%2)

def run : IO Unit := do
  let parts := (List.range 4).flatMap words
  IO.println "length,checks,possible,empty,overlaps"
  for n in [:8] do
    let mut ok := 0
    let mut empty := 0
    let mut overlaps := 0
    for target in words n do
      for a in parts do
        for b in parts do
          let found := peel a b target
          let candidates := (List.range (n+1)).filterMap fun m =>
            let body := (target.drop a.length).take m
            if a++body++b == target then some body else none
          unless found == candidates.head? do throw <| IO.userError "affixes"
          if found.isSome then ok := ok+1
          else if target.take a.length == a && target.drop (n-b.length) == b then
            overlaps := overlaps+1
          if found == some [] then empty := empty+1
    IO.println s!"{n},{2^n*parts.length^2},{ok},{empty},{overlaps}"

end Experiments.LWFrameStudy
