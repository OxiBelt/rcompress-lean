import RCompress.StudyBase

open RCompress Zstd Zstd.FSE

def view (t : Table) (n : Nat) (c : Array Nat) (y : Nat) :=
  (List.range n).map fun s =>
    match t.linear s y with
    | none => none
    | some (x,b) => some ((c[x]?.getD 0),b.length)

def refineClasses (t : Table) (n : Nat) (c : Array Nat) : Array Nat :=
  let signatures := (List.range t.cells.size).map (view t n c)
  let names := signatures.eraseDups
  (signatures.map (fun sig => names.idxOf sig)).toArray

def tables (t : Table) (n : Nat) (name : String) (project : Nat → Nat)
    (lookup : Nat → Nat → Nat × Nat) (showRows : Bool) : IO Unit := do
  let mut c := Array.replicate t.cells.size 0
  for i in [:t.cells.size] do
    let next := refineClasses t n c
    IO.println s!"{name} round {i+1} has {next.toList.eraseDups.length} classes"
    if next == c then break
    c := next
  for y in [:t.cells.size] do
    unless c[y]? == some (project y) do throw <| IO.userError "wrong quotient"
    for s in [:n] do
      let some (x,bits) := t.linear s y | throw <| IO.userError "no predecessor"
      unless lookup (project y) s == (project x,bits.length) do
        throw <| IO.userError "incorrect cost or class"
  IO.println s!"checked {t.cells.size*n} transitions for {name}"
  if !showRows then return
  for label in c.toList.eraseDups do
    let y := c.toList.idxOf label
    let signs := view t n c y
    let values := signs.map (fun m => match m with | none => 255 | some (k,w) => 8*k+w)
    IO.println s!"{name} {label} {values}"

def main (args : List String) : IO Unit := do
  let rows := args == ["--rows"]
  tables llTable 36 "LL" Zstd.Quotient.lit (Zstd.Quotient.atCell Zstd.Quotient.ll) rows
  tables mlTable 53 "ML" Zstd.Quotient.mat (Zstd.Quotient.atCell Zstd.Quotient.ml) rows
  tables ofTable 29 "OF" (fun _ => 0) (fun _ s => (0,Zstd.Seq.updateBits s)) rows
  for c in Zstd.Quotient.classes do
    IO.println s!"class {c.ll},{c.ml} probe totals {Zstd.Quotient.signature c}"
