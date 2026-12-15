import RCompress.Algorithms.Waves.TokenJump

open RCompress LZ LZ.Wave Direct

namespace DTokenStudy

def test (id w : Nat) (ts : List Token) : IO Unit := do
  let mut probes := 0
  let mut slots := 0
  let mut total := 0
  let mut base := 0
  let mut best := 0
  let mut saved := 0
  let menu := [mode w]
  let h := (List.range 64).map UInt8.ofNat
  let some out := LZ.decode ⟨256,1,258⟩ h ts | throw <| IO.userError "parse"
  for c in [0,Rebase.required ts,64,128,256] do
    let xs := Shortcut.program c ts
    let a := Period.fold w c (Direct.start w) ts
    unless a == scan w (Direct.start w) xs &&
        some a.issued == Local.Skip.estimate menu (fun _ => 1) xs &&
        perform menu h xs (Direct.plan w xs) == some out do throw <| IO.userError "plan"
    for i in [:ts.length+1] do
      let parts := [ts.take i,[],ts.drop i]
      unless parts.foldl (Period.fold w c) (Direct.start w) == a do
        throw <| IO.userError "split"
    if probes == 0 then base := a.issued
    if a.issued < base then saved := saved+1
    probes := probes+1
    slots := slots+xs.length
    total := total+ts.length
    best := a.issued
  IO.println s!"{id},{w},{total},{slots},{base},{best},{saved}"

end DTokenStudy

def main : IO Unit := do
  IO.println "case,width,token_steps,byte_steps,original,final,strict_cases"
  let data : List (List Token) :=
    [[],[.lit 8],[.copy 1 258],[.lit 2,.copy 3 19,.copy 1 23,.lit 9,.copy 4 31],
     [.copy 1 33,.copy 3 41,.copy 12 31],List.replicate 20 (.copy 2 8),
     (List.range 96).map (fun i => Token.lit (UInt8.ofNat i)),
     [.copy 17 111,.lit 9,.copy 1 258,.copy 5 29]]
  for (ts,id) in data.zipIdx do
    for w in [1,2,3,4,7,8,12,16,24,32,48,64] do DTokenStudy.test id w ts
