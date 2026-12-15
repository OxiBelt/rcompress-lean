import RCompress.Algorithms.Waves.ReversePackets

open RCompress LZ LZ.Wave Direct

namespace DSeamStudy

def test (w id : Nat) (ts : List Token) : IO Unit := do
  let mut cuts := 0
  let mut savings := 0
  let mut probes := 0
  let mut middle := 0
  let mut naive := 0
  for cap in [Rebase.required ts,32,64] do
    let cost := Period.cost w cap ts
    for i in [:ts.length+1] do
      let pre := ts.take i
      let rem := ts.drop i
      let a := Direct.left w cap pre
      let z := Back.priceOf w cap rem
      unless Direct.combine a z == cost && a.issued+z.price ≤ cost+1 do
        throw <| IO.userError "join"
      cuts := cuts+1
      if cost < a.issued+z.price then savings := savings+1
      for k in [:rem.length+1] do
        let mid := rem.take k
        let rest := rem.drop k
        let c := Period.fold w cap a mid
        let suffix := Back.priceOf w cap rest
        unless Direct.combine c suffix == cost do throw <| IO.userError "patch"
        probes := probes+1
        middle := middle+k
        naive := naive+ts.length
  IO.println s!"{w},{id},{cuts},{savings},{probes},{middle},{naive}"

end DSeamStudy

def main : IO Unit := do
  IO.println "width,case,cuts,one_saved,subpaths,middle_steps,whole_path_steps"
  let samples : List (List Token) := [[],[.lit 9,.lit 1],[.lit 2,.copy 3 24,.lit 3,.copy 7 19],
    List.replicate 13 (.copy 3 4),(List.range 25).map (fun i =>
      if i%3 == 1 then .lit (UInt8.ofNat i) else .copy (1+i%13) (3+i%8))]
  for (ts,id) in samples.zipIdx do
    for w in [1,2,3,4,6,8,12,16,24,32,64] do DSeamStudy.test w id ts
