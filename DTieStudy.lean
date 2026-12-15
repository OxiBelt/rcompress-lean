import RCompress.Algorithms.Waves.DirectWitness

open RCompress LZ LZ.Wave Direct

namespace DTieStudy

def all : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => (all n).flatMap fun xs => [Op.byte 0,.back 1,.back 3].map (·::xs)

def test (w n : Nat) : IO Unit := do
  let mut ties := 0
  let mut costly := 0
  let mut tied := 0
  let mut failed := 0
  let mut plans := 0
  for xs in all n do
    let chosen := scan w (Direct.start w) xs
    unless chosen == account (Direct.start w) (Direct.plan w xs) do
      throw <| IO.userError "trace"
    let mut count := 0
    let mut bad := false
    for tasks in allPlans [mode w] xs do
      let alt := account (Direct.start w) tasks
      unless decide (Better chosen alt) do throw <| IO.userError "domination"
      plans := plans+1
      if chosen.issued == alt.issued then
        count := count+1
        if chosen.used < alt.used then
          let zs := testWord (w-chosen.used)
          unless (scan w chosen zs).issued < (scan w alt zs).issued do
            throw <| IO.userError "prefix"
          bad := true
          costly := costly+1
    if bad then failed := failed+1
    if count > 1 then tied := tied+1
    ties := ties+count
  IO.println s!"{w},{n},{plans},{ties},{costly},{tied},{failed}"

end DTieStudy

def main : IO Unit := do
  IO.println "width,length,plans,minimum_plans,distinguishable_minima,tied_inputs,at_risk_inputs"
  for w in [1:7] do
    for n in [:8] do DTieStudy.test w n
