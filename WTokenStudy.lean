import RCompress.Algorithms.Waves.WavePackets

open RCompress RCompress.LZ LZ.Wave

namespace WTokenStudy

def cases : List (String × Nat × List Token) :=
  [("empty",0,[]),("lit",0,[.lit 7]),("chain",0,[.lit 1,.copy 1 258]),
   ("preset",10000,[.copy 61 3,.copy 1 5,.copy 4 66,.lit 127]),
   ("far",10000,[.copy 65 3]),("later",0,[.lit 1,.copy 1 31,.copy 33 3]),
   ("oversize",3,[.copy 1 (2^80)]),("zero",40,[.copy 2 0]),
   ("mixed",3,(List.range 13).flatMap fun i => [.lit (UInt8.ofNat i),.copy 2 (3+i)])]

def run (name : String) (h : Nat) (ts : List Token) (k : Nat) (m : List Mode) : IO Unit := do
  let p := Limits.mk 64 3 258
  let fee : Fee := fun t => t.stages+2
  let mut total := 0
  let expected := if check p h k ts then
    some (k-(program ts).length,(DP.solve m fee (program ts)).map DP.Path.cost) else none
  for i in [:ts.length+1] do
    let parts := [[],ts.take i,[],ts.drop i,[]]
    unless Input.estimate m fee p h k parts == expected do throw <| IO.userError "packets"
    total := total+1
  let visits := probes p h k ts
  let ops := Input.proposed p h k ts
  unless ops ≤ k && visits+ops ≤ 2*k+1 do throw <| IO.userError "preflight"
  IO.println s!"{name},{h},{k},{m.length},{ts.length},{total},{expected.isSome},{expected.bind Prod.snd |>.isSome},{visits},{ops}"

end WTokenStudy

def main : IO Unit := do
  IO.println "case,history,credit,modes,tokens,cuts,source_ok,schedulable,checks,operations"
  for (name,h,ts) in WTokenStudy.cases do
    for k in [0,7,128,258,259,512] do
      for ms in [[],Profile.menu 3] do WTokenStudy.run name h ts k ms
