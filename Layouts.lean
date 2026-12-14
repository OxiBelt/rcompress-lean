import RCompress.StudyBase

open RCompress PrefixCode

def checkLayouts : IO Unit := do
  let mut cases := 0
  let mut trials := 0
  for ws in [[1,1], [1,2,2], [2,2,2,2], [1,2,3,4,4], [2,2,3,3,3,3]] do
    for order in [Order.shorterFirst, .longerFirst] do
      let t := Tree.compile (fastEntries order ws 4)
      for model in [Model.mk (fun _ => 1) 1 0, Model.mk (fun i => i*i+1) 2 1,
          Model.mk (fun i => if i == 1 then 100 else 1) 1 2] do
        let rows := solve model 16 t
        for b in [:17] do
          let actual := atBudget rows b
          let candidates := feasible b t
          let best := (candidates.map (model.work t)).min?
          unless actual.plan.slots ≤ b && best == some actual.weight do
            throw <| IO.userError s!"layout mismatch widths {ws} budget {b}"
          cases := cases+1
          trials := trials + candidates.length
  IO.println s!"checked {cases} layout optimizations against {trials} feasible plans"

def profiles : List (String × Model) := [
  ("uniform",⟨fun _ => 1,1,0⟩),
  ("uniform+setup",⟨fun _ => 1,1,2⟩),
  ("literal-hot",⟨fun x => if 97 ≤ x && x ≤ 122 then 64 else 1,1,1⟩),
  ("length-hot",⟨fun x => if 256 ≤ x && x ≤ 285 then 64 else 1,1,1⟩),
  ("one-block",⟨fun x => if x == 256 then 1 else if x < 32 then 1 else 0,2,3⟩)]

def profile : IO Unit := do
  let tree := Tree.compile (fastEntries .shorterFirst fixedWidths 9)
  IO.println "profile,budget,scalar,best_single_table,adaptive,slots"
  for (name,m) in profiles do
    let rows := solve m 128 tree
    for b in [0,4,8,16,32,64,128] do
      let best := atBudget rows b
      let baseline := m.scalar tree
      let root := ((jumps m tree b).map Choice.weight).foldl min baseline
      let reader := PrefixCode.compile tree best.plan
      unless best.weight ≤ root && best.weight == m.work tree best.plan &&
          best.plan.slots ≤ b do throw <| IO.userError "bad plan"
      for s in [:288] do
        let entry := Deflate.fixedWord s
        for tail in [[],[true],[true,false,true,false,true,false,true,false,true]] do
          unless reader (entry ++ tail) == some (s,tail) do
            throw <| IO.userError "bad dispatch"
      IO.println s!"{name},{b},{baseline},{root},{best.weight},{best.plan.slots}"

def checkShortInputs : IO Unit := do
  let t := skewTree
  let result := synthesize skewModel 8 t
  unless result.weight == 124 && result.plan.slots == 8 do
    throw <| IO.userError "missing strict specialization"
  let read := PrefixCode.compile t result.plan
  for n in [:10] do
    for i in [:2^n] do
      let bits := Wire.low n i
      unless read bits == t.read bits do throw <| IO.userError "invalid short dispatch"
  IO.println s!"skewed prefix tree optimum {result.weight}, {result.plan.slots} slots, 1023 input checks"

def main : IO Unit := do
  checkLayouts
  checkShortInputs
  profile
