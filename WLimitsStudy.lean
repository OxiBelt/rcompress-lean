import RCompress.Algorithms.Waves.WaveLimits

open RCompress RCompress.LZ LZ.Wave
namespace WLimitsStudy

def programs : List (String × List Op) :=
  let group (i : Nat) : List Token :=
    [.lit (UInt8.ofNat i),.copy (i%3+1) 3,.copy (i%5+1) 4]
  [("one",List.replicate 32 (.back 1)),("five",List.replicate 32 (.back 5)),
   ("external",List.replicate 32 (.back 32)),("tokens",program ((List.range 4).flatMap group)),
   ("ramp",(List.range 32).map (fun i => Op.back (i+1))),
   ("pairs",(List.range 32).map (fun i => if i%2 == 0 then .byte 1 else .back 1))]

def test (name : String) (xs : List Op) (w r : Nat) : IO Unit := do
  let h := (List.range 32).map UInt8.ofNat
  let some v := execute h xs | throw <| IO.userError "program"
  let m := Mode.mk w r
  let mut floor := 0
  let mut checked := 0
  let mut legal := 0
  let mut changes := 0
  let mut longest := 0
  for j in [1:xs.length+1] do
    let minAt := earliest xs m j
    unless floor ≤ minAt && minAt ≤ j && (w == 0 || minAt < j) do
      throw <| IO.userError "bounds"
    if minAt > floor then changes := changes+1
    floor := minAt
    for i in [:j] do
      let ops := (xs.drop i).take (j-i)
      let haveBytes := h++v.take i
      let got := materialize haveBytes ops r
      if let some out := got then
        unless out == (v.drop i).take (j-i) do throw <| IO.userError "values"
      let ok := decide (j-i ≤ w) && got.isSome
      unless ok == (minAt ≤ i) do throw <| IO.userError "interval"
      checked := checked+1
      if ok then
        legal := legal+1
        longest := max longest (j-i)
  IO.println s!"{name},{w},{r},{checked},{legal},{longest},{changes},{floor}"

end WLimitsStudy

def main : IO Unit := do
  IO.println "pattern,width,stages,intervals,admissible,longest,advances,last_lower"
  for (name,xs) in WLimitsStudy.programs do
    for w in [0,1,5,8,16,32] do
      for r in [:6] do WLimitsStudy.test name xs w r
