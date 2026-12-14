import RCompress.Algorithms.GuardTable

open RCompress LZ Deflate Screen

namespace GuardStudy

deriving instance Hashable for Meter

def trials : Array Token := #[.lit 0,.lit 255] ++
  ((List.range 8).map fun i => Token.copy (if i == 0 then 1 else 2^(i+1)+1) 3).toArray

def first := Meter.mk 0 0 1

/-- Count fixed bits from the actual token emission. -/
def advance (s : Meter) (t : Token) : Meter :=
  let bits := (emit fixedLL fixedD (some t)).length
  let gain := match t with
    | .lit _ => bits-1
    | .copy .. => 10
  ⟨s.n+1,s.sum+gain,(s.phase+bits)%8⟩

def accept (s : Meter) (pos : Nat) :=
  s.n ≤ 8 || (s.n == 9 && s.sum < 90) || s.sum ≤ 80+(s.phase+pos)%8

def mask (known : Option Nat) (s : Meter) : Nat :=
  match known with
  | some p => if accept s p then 1 else 0
  | none => (List.range 8).foldl (fun acc p => 2*acc + if accept s p then 1 else 0) 0

def survey : Array (Array Meter) := Id.run do
  let mut rows := #[#[first]]
  for n in [:12] do
    let mut next := #[]
    let mut seen : Std.HashSet Meter := {}
    for s in rows[n]! do
      for t in trials do
        let q := advance s t
        unless seen.contains q do
          seen := seen.insert q
          next := next.push q
    rows := rows.push next
  return rows

/-- Minimize a finite acyclic horizon by output and child identifiers.
    After twelve tokens any continuation goes to rejecting sink 0. -/
def solve (layers : Array (Array Meter)) (known : Option Nat) : IO Unit := do
  let mut assigned : Std.HashMap Meter Nat := {}
  let mut shapes : Std.HashMap (Nat × Array Nat) Nat := {}
  let mut left : Std.HashMap Nat Nat := {}
  let mut right : Std.HashMap Nat Nat := {}
  let mut checks := 0
  shapes := shapes.insert (0,Array.replicate 10 0) 0
  for depth in [:13] do
    let n := 12-depth
    for s in layers[n]! do
      let children := trials.map fun token => assigned.getD (advance s token) 0
      let pair := (mask known s,children)
      let i := shapes.getD pair shapes.size
      shapes := shapes.insert pair i
      assigned := assigned.insert s i
      if known.isNone then
        let idx := Residual.number s
        unless left.getD i idx == idx && right.getD idx i == i do
          throw <| IO.userError "different partitions"
        left := left.insert i idx
        right := right.insert idx i
        let tokens := Residual.realize s
        unless LZ.decode limits (List.replicate 257 0) tokens |>.isSome do
          throw <| IO.userError "illegal prefix"
        for pos in [:8] do
          let fast := Residual.table tokens pos
          unless fast == accept s pos && fast == Screen.probe pos tokens do
            throw <| IO.userError "lookup"
          checks := checks+1
        for t in trials do
          let next := advance s t
          let some state := (if h : idx < Residual.size then some (Fin.mk idx h) else none) |
            throw <| IO.userError "identifier"
          unless (Residual.follow state t).val == Residual.number next do
            throw <| IO.userError "transition"
          checks := checks+1
  if known.isNone then
    unless shapes.size == Residual.size && left.size == shapes.size &&
        right.size == left.size do throw <| IO.userError "coverage"
  let label := (known.map toString).getD "any"
  IO.println s!"{label},{assigned.size},{shapes.size},{checks}"

end GuardStudy

def main : IO Unit := do
  IO.println "phase,reachable_summaries,classes,table_checks"
  let rows := GuardStudy.survey
  GuardStudy.solve rows none
  for p in [:8] do GuardStudy.solve rows (some p)
