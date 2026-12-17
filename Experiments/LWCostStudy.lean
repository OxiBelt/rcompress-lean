import RCompress.Formats.Shared.Search.ProbeBudget

namespace Experiments.LWCostStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def alternatives (w : Nat) : List Job → List Nat
  | [] => [0]
  | j::js => (alternatives w js).flatMap fun c => [c+w,c+j.rows.length]

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "workload,population,classes,slots,byWord,byRank,minimum,oraclePlans,validAffix,absentAffix"
  for (sizes,k) in [[255],[128,64,32,16,15],[8,16,24,32,64,111],[]].zipIdx do
    let ts := if sizes.isEmpty then s.transforms else
      ((sizes.zipIdx.flatMap fun (n,j) =>
        (List.range n).map fun i =>
          Transform.mk [UInt8.ofNat j] (.all (.shift i)) [0])).toArray
    let js := jobs ts
    for w in [0,1,2,8,15,16,32,63,64,128,255,256,32768] do
      let planned := budget w fewer js
      let a := budget w (fun _ _ => .words) js
      let b := budget w (fun _ _ => .transforms) js
      let choices := if js.length ≤ 8 then alternatives w js else []
      let c := visits w fewer js [0,98,99,0]
      let d := visits w fewer js [255]
      unless planned ≤ min a b && max c d ≤ planned && b == ts.size &&
          (choices.isEmpty || choices.min? == some planned) do throw <| IO.userError "minimum"
      IO.println s!"{k},{w},{js.length},{w*ts.size},{a},{b},{planned},{choices.length},{c},{d}"

end Experiments.LWCostStudy
