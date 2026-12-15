import RCompress.Algorithms.Waves.ReverseCarry

open RCompress LZ LZ.Wave Direct

namespace DBackStudy

def words : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs =>
      [Op.byte 4,.back 1,.back 2,.back 4].map (·::xs)

def test (w n : Nat) : IO Unit := do
  let mut streams := 0
  let mut prices := 0
  let mut final := 0
  let mut saves := 0
  let mut summaries := []
  for xs in words n do
    let z := Back.summarize w xs
    let optimum := ((allPlans [mode w] xs).map List.length).min?
    unless optimum == some z.price && z.room < w do throw <| IO.userError "optimum"
    for o in [1:w+1] do
      let a : Carry := ⟨7,o⟩
      let amount := (scan w a xs).issued
      unless z.value a == amount do throw <| IO.userError "projection"
      if amount < z.price+7 then saves := saves+1
      prices := prices+1
    if !summaries.contains z then summaries := z::summaries
    streams := streams+1
    final := final+z.price
  IO.println s!"{w},{n},{streams},{summaries.length},{final},{prices},{saves}"

end DBackStudy

def main : IO Unit := do
  IO.println "width,length,streams,distinct_summaries,issue_total,projections,one_saved"
  for w in [1,2,3,4,5,6,8] do
    for n in [:7] do DBackStudy.test w n
