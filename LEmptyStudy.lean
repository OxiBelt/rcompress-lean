import RCompress.Formats.Container.EmptySeparation

open RCompress RCompress.Container Gaps

namespace LEmptyStudy

def sample (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | n+1 => (sample k n).flatMap fun xs => (List.finRange k).map (·::xs)

def check (p : Policy) (s : Brotli.Standard) (k n : Nat) : IO Unit := do
  let words := sample k n
  let mut ok := 0
  let mut trials := 0
  for a in words do
    for b in words do
      let word := data p.profile.convention a
      let endBytes := appendix b
      let expected := if a == b then some (List.replicate n ([] : Bytes)) else none
      let result := unpack p s 0 (word++endBytes)
      let out := Stream.Extraction.decode p s 0 Stream.full [word,[],endBytes]
      unless result == expected && out.map (fun r => (r.1.visible,r.2)) ==
          expected.map (·,0) do throw <| IO.userError "empty content"
      if result.isSome then ok := ok+1
      trials := trials+1
  IO.println s!"{p.profile.convention == .ordering},{p.profile.paddingAfterFooter},{k},{n},{trials},{ok}"

end LEmptyStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering_bit,padding_after,radix,cells,tests,accepted"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      for (k,n) in [(1,2),(2,4),(3,3),(4,3),(5,2),(16,1)] do
        LEmptyStudy.check {profile := ⟨c,pad⟩} s k n
