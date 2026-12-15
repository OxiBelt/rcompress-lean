import RCompress.Algorithms.Waves.CheckedChoice

open RCompress LZ LZ.Wave Rebase

namespace WReadStudy

def test (label : String) (ts : List Token) (window : Nat) : IO Unit := do
  let p : Limits := ⟨window,3,258⟩
  let h := [1,2,3,4,5,6,7,8].map UInt8.ofNat
  let f : Fee := fun m => 3+m.stages
  let menu : List Mode := [⟨8,0⟩,⟨8,1⟩,⟨8,2⟩]
  let mut refused := 0
  let mut impossible := 0
  let mut ok := 0
  let mut full := 0
  for k in [0,1,3,6,7,9,12,24,258] do
    let expected := (decode p h ts).filter fun x => decide (x.length ≤ k)
    unless Policy.read p h k ts menu f (3*k) window == expected do
      throw <| IO.userError "fallback"
    if expected.isSome then full := full+1
    for allowed in [0,1,3,6,13,128] do
      for budget in [0,3,4,5,6,8,10,18,100] do
        let ans := Policy.plan p h.length k ts menu f budget allowed
        let result := Policy.read p h k ts menu f budget allowed
        match ans with
        | .refused =>
          unless expected.isNone && result.isNone do throw <| IO.userError "source"
          refused := refused+1
        | .infeasible =>
          unless expected.isSome && result.isNone do throw <| IO.userError "resource"
          impossible := impossible+1
        | .chosen choice =>
          unless result.isSome && result == expected && choice.price ≤ budget &&
              choice.history ≤ min allowed window do throw <| IO.userError "chosen"
          ok := ok+1
  IO.println s!"{label},{window},{full},{refused},{impossible},{ok}"

end WReadStudy

def main : IO Unit := do
  IO.println "case,window,scalar_accepted,refused,unaffordable,chosen"
  let cases : List (String × List Token) :=
    [("empty",[]),("literal",[.lit 7]),("copy",[.copy 1 12]),("mixed",[.lit 3,.copy 7 6]),
     ("zero",[.copy 0 3]),("far",[.copy 9 3]),("partial",[.copy 4 2]),
     ("oversize",[.copy 1 259]),("huge",[.copy 1 (2^64)]),("nested",[.copy 4 3,.copy 1 9])]
  for (label,ts) in cases do
    for window in [0,1,4,8,16] do WReadStudy.test label ts window
