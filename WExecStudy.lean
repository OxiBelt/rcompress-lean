import RCompress.Algorithms.Waves.WaveExecution

open RCompress RCompress.LZ LZ.Wave
namespace WExecStudy

def tokens (i : Nat) : List Token :=
  let d := i%6+1
  [.lit (UInt8.ofNat i),.copy d (3+i%11),.lit 32,.copy (i%5+1) (3+(i*7)%29),
   .copy 8 (3+(i*91)%19),.lit 72]

def check (w : Nat) (malformed : Bool) : IO Unit := do
  let m := Mode.mk w (roundsFor w 1)
  let p := Limits.mk 32 3 258
  let h := (List.range 8).map UInt8.ofNat
  let mut tests := 0
  let mut issued := 0
  let mut isolated := 0
  let mut accepted := 0
  let mut tooShallow := 0
  for i in [:256] do
    let ts := tokens i ++ (if malformed then [Token.copy 0 3] else [])
    let n := (program ts).length
    let ps := uniformPlan m n
    let root := decode p h ts
    for k in [n-1,n,n+1] do
      let result := Wave.read [m] p h k ts ps
      unless result == root.filter (fun bs => bs.length ≤ k) && ps.length == rounds w n do
        throw <| IO.userError "stream"
      tests := tests+1
      if result.isSome then accepted := accepted+1
    if !malformed then
      issued := issued+ps.length
      isolated := isolated+(ts.map fun t => rounds w t.size).sum
      let direct := Mode.mk w 0
      if (Wave.read [direct] p h n ts (uniformPlan direct n)).isNone then tooShallow := tooShallow+1
      for bad in [[],ps.dropLast,ps++[⟨m,1⟩],⟨m,0⟩::ps,⟨m,w+1⟩::ps,
          ⟨⟨w+1,0⟩,1⟩::ps] do
        unless (Wave.read [m] p h n ts bad).isNone do throw <| IO.userError "bad plan"
  IO.println s!"{w},{m.stages},{malformed},{tests},{accepted},{isolated},{issued},{tooShallow}"

end WExecStudy

def main : IO Unit := do
  IO.println "width,stages,bad_token,trials,accepted,isolated_issues,joint_issues,insufficient_direct"
  for w in [1,2,3,4,7,8,16,32,64] do
    for bad in [true,false] do WExecStudy.check w bad
