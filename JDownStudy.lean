import RCompress.Algorithms.Waves.PreferenceKey
import RCompress.Algorithms.Waves.DownwardSelection

open RCompress.LZ.Wave Preference Preference.Demo

def words : Nat → List (List Item)
  | 0 => [[]]
  | n+1 =>
    let suffixes := words n
    [Item.mk 0 0 0,⟨0,1,1⟩,⟨0,1,2⟩,⟨1,2,3⟩].flatMap fun x => suffixes.map (x::·)

def main : IO Unit := do
  IO.println "n,words,good_mismatches,wrong_mismatches"
  for n in [:8] do
    let inputs := words n
    let mut errors := 0
    let mut negative := 0
    let ok (x : Item) := decide (x.score ≤ 0)
    let reversed (x : Item) := decide (1 ≤ x.score)
    for xs in inputs do
      let result := order.prune xs
      if result.filter ok != order.prune (xs.filter ok) then errors := errors+1
      if result.filter reversed != order.prune (xs.filter reversed) then negative := negative+1
    unless errors == 0 && (n < 2 || negative > 0) do throw <| IO.userError "downward"
    IO.println s!"{n},{inputs.length},{errors},{negative}"
