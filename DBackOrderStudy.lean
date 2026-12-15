import RCompress.Algorithms.Waves.ReverseOrder

open RCompress LZ LZ.Wave Direct

namespace DBackOrderStudy

def test (w : Nat) : IO Unit := do
  let mut checked := 0
  let mut ties := 0
  let mut losses := 0
  let mut distinct := 0
  let data := (List.range 5).flatMap fun n =>
    (List.range w).map fun r => Back.summarize w (.back (r+1)::List.replicate n (.back 1))
  unless data.eraseDups.length == 5*w do throw <| IO.userError "witness"
  for x in data do
    for y in data do
      let projected := (List.range' 1 w).all fun i =>
        x.value ⟨0,i⟩ ≤ y.value ⟨0,i⟩
      unless projected == decide (Back.Better x y) do throw <| IO.userError "universal"
      if x.price == y.price then
        ties := ties+1
        if !projected then losses := losses+1
      if x != y then distinct := distinct+1
      checked := checked+1
  IO.println s!"{w},{data.length},{checked},{ties},{losses},{distinct}"

end DBackOrderStudy

def main : IO Unit := do
  IO.println "width,profiles,ordered_pairs,closed_ties,unsafe_directions,different"
  for w in [1,2,3,4,5,7,8,11,16,24,32,48] do DBackOrderStudy.test w
