import RCompress.Formats.Deflate.AliasLearned

open RCompress LZ Wire Deflate Deflate.Variant

namespace DTrainStudy

def mix (ws : List Nat) (k m : Nat) : List Token :=
  let lits := (ws.zipIdx).flatMap fun (n,i) => List.replicate n (Token.lit (UInt8.ofNat i))
  lits ++ List.replicate k (.copy 1 257) ++ List.replicate m (.copy 1 258)

def run (name : String) (ts : List Token) : IO Unit := do
  let trial := Learn.plan ts
  let b := trial.spec
  let target := Learn.fast ts
  let x := Learn.data false ts
  let y := Learn.data true ts
  let expected := Learn.book trial.use284 ts
  let h : Bytes := [8]
  let k := (ts.map Token.size).sum
  let suffix := low 13 7201
  let some (out,[]) := expand (Training.train ts).ll (Training.train ts).dd 1 h k x
    | throw <| IO.userError "baseline"
  unless Learn.collapse (Learn.weights ts) == Learn.weights (Learn.sample true ts) &&
      b.literals == expected.literals && b.distances == expected.distances &&
      trial.use284 == (y.length < x.length) && target == Learn.solve ts &&
      target.length == min x.length y.length &&
      tokens b.ll b.dd (ts.length+1) (target++suffix) == some (ts,suffix) &&
      expand b.ll b.dd 1 h k (target++suffix) == some (out,suffix) &&
      (readBody b.ll b.dd (ts.length+1) target).isSome == !trial.use284 do
    throw <| IO.userError "choice"
  IO.println s!"{name},{ts.length},{count258 ts},{x.length},{y.length},{trial.use284},{extension b},{ordinary b},{k}"

end DTrainStudy

def main : IO Unit := do
  IO.println "groups,tokens,n258,strict,alternate,used284,width284,width285,decoded"
  for (name,ws) in [("none",[]),("even",[1,1,1,1,1]),("small",[2,3,5,8]),
      ("powers",[1,2,4,8,16,32]),("tail",[1,2,3,5,8,13,21,34]),
      ("flat",List.replicate 128 1)] do
    for (k,m) in [(0,0),(0,1),(1,1),(8,1),(17,1),(32,1),(64,1),(80,2),(128,8),(32,32)] do
      DTrainStudy.run s!"{name}-{k}" (DTrainStudy.mix ws k m)
