import RCompress.Prefix.ThresholdQuotient

open RCompress PrefixCode Wire

namespace ZThresholdStudy

/-- Walk every possible continuation by choosing the number of
    unresolved nodes at the next level. Charge one internal node
    against a budget of leaves minus one. -/
def rows (level openNodes budget : Nat) : Nat → List (List Nat)
  | 0 => []
  | n+1 => Id.run do
    let mut out := [List.replicate (2*openNodes) level]
    for next in [1:min budget (2*openNodes)+1] do
      let leaves := List.replicate (2*openNodes-next) level
      let more := rows (level+1) next (budget-next) n
      out := out ++ more.map (leaves ++ ·)
    return out

def allBits := (List.range 12).flatMap fun n =>
  (List.range (2^n)).map fun x => Wire.high n x

def compare (label : String) (ws : List Nat) : IO Unit := do
  unless Threshold.Full ws do throw <| IO.userError "incomplete"
  if h : Fits ws 11 then
    let parse := (fastBook .longerFirst ws h).parse
    let key := Threshold.pack ws
    let bytes := Threshold.load key
    unless bytes == Threshold.row ws do throw <| IO.userError "pack"
    let mut success := 0
    let mut wrap := 0
    let mut consumed := 0
    let mut comparisons := 0
    for xs in allBits do
      let original := (parse xs).map Prod.snd
      let got := Threshold.next bytes xs
      unless got == original do throw <| IO.userError s!"boundary {label} {repr xs}"
      if let some tail := got then
        success := success+1
        consumed := consumed+xs.length-tail.length
      let wrong := Threshold.wrapped bytes xs.length (value xs.reverse)
      if Threshold.consume xs.length wrong xs != got then wrap := wrap+1
      comparisons := comparisons+min 10 xs.length
    IO.println s!"{label},{ws.length},{key.toNat},{allBits.length},{success},{consumed},{comparisons},{wrap}"
  else throw <| IO.userError "infeasible lengths"

def survey : IO Unit := do
  IO.println "name,slots,key,queries,accepted,consumed,variable_lanes,wrong_wrap"
  let mut keys : Std.HashSet Nat := {}
  let mut i := 0
  for ws in rows 1 1 8 11 do
    let code := Threshold.pack ws
    if keys.contains code.toNat then throw <| IO.userError "collision"
    keys := keys.insert code.toNat
    let spaced := ws.reverse.flatMap fun w => [0,w]
    unless code == Threshold.pack spaced do throw <| IO.userError "permutation"
    compare s!"tree-{i}" ws
    compare s!"sparse-{i}" spaced
    i := i+1
  for k in Threshold.levels do compare s!"bound-{k}" (Threshold.high k)

end ZThresholdStudy

def main : IO Unit := ZThresholdStudy.survey
