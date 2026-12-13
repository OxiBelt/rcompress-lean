import Checks.Common

namespace Checks
open RCompress Deflate Deflate.Dynamic Deflate.Describe

def compareHeader (m : Metadata) (xs : List Nat) : IO Unit := do
  let old := Dynamic.DP.optimize m.alphabet none xs
  let fresh := quote m xs
  verify "header objective" (old.map List.length == fresh.map Quote.price)
  if let some q := fresh then
    let bits := render m.alphabet q.commands
    verify "header cost" (bits.length == q.price)
    verify "header reconstruction" (readWidths m.alphabet none xs.length bits == some (xs,[]))
  verify "command limit" (work xs ≤ 141*xs.length)

def headerRuns : IO Unit := do
  let direct := directMeta Dynamic.dense
  let favor : Metadata := ⟨286,30,runFields,by decide +kernel⟩
  let onlyZero : Metadata := ⟨286,30,[0,1,1,0],by decide +kernel⟩
  let mut problems := 0
  for n in [:6] do
    for xs in Experiments.words n do
      for m in [direct,favor,onlyZero] do
        compareHeader m (xs.map UInt8.toNat)
        problems := problems + 1
  for n in [0,1,2,3,5,6,7,10,11,12,137,138,139,140,256,318] do
    let widths := List.replicate n 0
    compareHeader favor widths
    compareHeader onlyZero widths
  for prev in [none,some 0,some 1,some 15] do
    for w in [0,1,2,15] do
      for n in [0,1,2,3,4,6,10,11,12,138,139,318] do
        let all := Dynamic.DP.allRuns.filter (fun r =>
          decide (r.enabled prev) && r.value prev == w && r.count ≤ n)
        verify "run catalogue" (options prev w n == all)
  for b in [Dynamic.dense,Training.train [],Training.train [.lit 65,.copy 1 200]] do
    verify "same menu size" ((standard.encode b).length == (baseline.encode b).length)
  IO.println s!"checked {problems} short header alphabets, disabled symbols and repeat boundaries"

end Checks
