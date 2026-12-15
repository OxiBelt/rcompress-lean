import RCompress.Algorithms.Waves.DirectReplay

open RCompress LZ LZ.Wave Rebase

namespace DReplayStudy

def test (id : Nat) (ts : List Token) (w : Nat) : IO Unit := do
  let p : Limits := ⟨128,3,258⟩
  let h := (List.range 32).map UInt8.ofNat
  let menu := [Direct.mode w]
  let mut checked := 0
  let mut yes := 0
  let mut tasks := 0
  let mut differences := 0
  for credit in [0,21,256] do
    for allowed in [0,4,16,128] do
      for budget in [0,1,2,3,5,8,16,32,128,256] do
        let ans := Direct.Period.consume Buffer.prepend p h credit ts w budget allowed []
        let source := (LZ.decode p h ts).filter (fun v => v.length ≤ credit)
        let ref := Policy.plan p h.length credit ts menu (fun _ => 1) budget allowed
        checked := checked+1
        match ref with
        | .chosen z =>
          unless ans.map List.reverse == source do throw <| IO.userError "replay"
          let some other := Direct.Period.choose ts w budget allowed | throw <| IO.userError "miss"
          unless z.history == other.history && z.price == other.price &&
              other.tasks.length == z.price do throw <| IO.userError "objective"
          if z.tasks != other.tasks then differences := differences+1
          tasks := tasks+other.tasks.length
          yes := yes+1
        | _ => unless ans.isNone do throw <| IO.userError "admission"
  IO.println s!"{id},{w},{checked},{yes},{tasks},{differences}"

end DReplayStudy

def main : IO Unit := do
  IO.println "case,width,queries,success,issues,different_equivalent_plans"
  let data : List (List Token) := [[],[.lit 9],[.copy 1 29],[.copy 12 33,.lit 9,.copy 2 56],
    [.lit 5,.copy 2 8,.copy 3 12],List.replicate 16 (.copy 3 8),
    [.copy 1 (2^40)],[.copy 0 27],[.copy 52 3]]
  for (ts,id) in data.zipIdx do
    for w in [1,2,3,4,7,8,16,32] do DReplayStudy.test id ts w
