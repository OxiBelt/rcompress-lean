import RCompress.Algorithms.Waves.PreferenceSelect

open RCompress.LZ.Wave Preference Preference.Demo

def strings : Nat → List (List Item)
  | 0 => [[]]
  | n+1 =>
    let smaller := strings n
    [Item.mk 0 0 0,⟨0,1,1⟩,⟨1,2,2⟩,⟨1,2,3⟩].flatMap fun x => smaller.map (x::·)

def main : IO Unit := do
  IO.println "n,words,keys,cutoffs,checks,outputs"
  let k := key 97
  for n in [:8] do
    let mut checks := 0
    let mut results := 0
    let cases := strings n
    for xs in cases do
      let expected := order.prune xs
      for m in [1,2,31] do
        let selected := k.modulate m
        for cutoff in [0,3,7] do
          unless selected.adaptive cutoff xs == expected do
            throw <| IO.userError "stable order"
          checks := checks+1
      results := results+expected.length
    IO.println s!"{n},{cases.length},3,3,{checks},{results}"
