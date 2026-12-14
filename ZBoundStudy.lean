import RCompress.Experiments.RatioInputs

open RCompress Zstd Zstd.Compact
namespace ZBoundStudy

def trial (p : Seq.Count.Rule) (n : Nat) (bs : List Block) (length : Nat) : IO Unit := do
  let source := Ratio.input bs
  let some dst := project p source | throw <| IO.userError "syntax"
  let msg : Bytes := List.replicate length 0
  unless decodeWith p http length source == some msg && decode http length dst == some msg &&
      decode http length source == (if p == .numeric then none else some msg) do
    throw <| IO.userError "validity"
  let k := scale p
  let gap := (k+3)*dst.length-k*source.length
  let policy := if p == .firstByte then "first" else "numeric"
  unless gap ≥ 18 && source.length-dst.length == 3*(bs.filter (·.kind == 2)).length do
    throw <| IO.userError "ratio"
  IO.println s!"{policy},{n},{bs.length},{length},{source.length},{dst.length},{source.length-dst.length},{gap}"

end ZBoundStudy

def main : IO Unit := do
  IO.println "rule,index,blocks,output,source,result,saving,slack"
  for n in [0,1,2,3,4,8,16,32,64,128,256] do
    ZBoundStudy.trial .firstByte n (Ratio.standard n) (10+3*n)
    ZBoundStudy.trial .numeric n (Ratio.numeric n) 0
