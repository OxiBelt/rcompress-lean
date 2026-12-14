import RCompress.StudyBase
import Std

open RCompress RCompress.Zstd.Huffman RCompress.Zstd.Huffman.Dyadic RCompress.Experiments.Bank

/-!
  Column generation in exact rational arithmetic. This is a discovery
  experiment, with limits on pivots and rounds. The separate certificate
  and witnesses in RCompress are the proofs of the integral bounds.
-/

abbrev Row := Array Rat
structure Tableau where
  matrix : Array Row
  labels : Array Nat
  objective : Row
deriving Repr

def init (ls : Array (List Nat)) : Tableau :=
  let a : Row := #[253] ++ Array.replicate 12 1 ++ #[0]
  let b : Row := #[2047] ++ ((List.range 12).toArray.map fun k => Rat.ofInt (weightMass k)) ++ #[0]
  let raw : Array Row := #[a,b] ++ ls.map fun k => #[0] ++ k.toArray.map (fun (w : Nat) => -(Rat.ofInt w)) ++ #[1]
  let id := (Array.range raw.size).map (14+·)
  ⟨raw.mapIdx fun i r => r ++ (Array.replicate raw.size 0).set! i 1, id,
     Array.replicate 13 0 ++ #[-1] ++ Array.replicate raw.size 0⟩

def pivot (t : Tableau) : Option Tableau := do
  let j ← (Array.range t.objective.size).find? (fun j => j > 0 && t.objective[j]! < 0)
  let mut best : Option (Rat × Nat × Nat) := none
  for h : i in [:t.matrix.size] do
    let r := t.matrix[i]
    if r[j]! > 0 then
      let q := (r[0]! / r[j]!,t.labels[i]!,i)
      if best.all (fun r => q.1 < r.1 || (q.1 == r.1 && q.2.1 < r.2.1)) then best := some q
  let (_,_,k) ← best
  let scale := t.matrix[k]![j]!
  let line := t.matrix[k]!.map (·/scale)
  let reduce := fun (r : Row) => r.mapIdx fun i v => v - r[j]! * line[i]!
  return ⟨t.matrix.mapIdx (fun i r => if i == k then line else reduce r), t.labels.set! k j,
    reduce t.objective⟩

def solve (start : Tableau) : Nat → Tableau
  | 0 => start
  | n+1 => match pivot start with
    | none => start
    | some t => solve t n

def hist (t : Tableau) : Row := Id.run do
  let mut a : Row := Array.replicate 12 0
  for i in [:t.matrix.size] do
    let k := t.labels[i]!
    if k ≤ 12 then a := a.set! (k-1) t.matrix[i]![0]!
  return a

def scale (r : Row) : List Nat :=
  let d := r.foldl (fun a x => Nat.lcm a x.den) 1
  r.toList.map fun x => (x * Rat.ofInt d).num.toNat

def search (ls : Array (List Nat)) : Nat → Array (List Nat) × Tableau
  | 0 => (ls,solve (init ls) 2000)
  | fuel+1 =>
    let t := solve (init ls) 2000
    let r := hist t
    let k := PrefixCode.PM.dense (scale r) 5
    let price := (r.zip k.toArray).foldl (fun a e => a + e.1 * Rat.ofInt e.2) (0 : Rat)
    if t.objective[0]! ≤ price then (ls,t) else search (ls.push k) fuel

def result :=
  let (ls,t) := search #[early,middle,late] 200
  let positive : Array (List Nat × Rat) := (ls.zip (t.objective.extract 16 t.objective.size)).filter (fun (p : List Nat × Rat) => 0 < p.2)
  (ls.size,t.objective[0]!,hist t, t.objective.extract 14 16,
    positive.map fun (p : List Nat × Rat) => (p.1,p.2,(describe p.1).bytes.length))

def write (xs : Bytes) : IO Unit := do
  (← IO.getStdout).write ⟨xs.toArray⟩

def main (args : List String) : IO Unit := do
  match args with
  | ["source"] => write source
  | ["one"] => write (packet false)
  | ["four"] => write (packet true)
  | [] =>
    IO.println (repr result)
    for b in [false,true] do
      let bytes := packet b
      unless Zstd.decode Zstd.http source.length bytes == some source do
        throw <| IO.userError "hard tree frame"
      IO.println s!"{source.length} literals, four streams {b}, {bytes.length} bytes"
    let mut wins := 0
    let mut hits := 0
    let mut ties := 0
    for n in [1:256] do
      for j in [0:10] do
        let raw := cycles 32
        let ws := ((raw.take (7*j) ++ List.replicate 29 0 ++ raw.drop (7*j)) ++ [0,5]).rotateLeft n
        if (finish ws).isSome then
          let a := small ws
          let b := train ws
          let best := send ws
          unless best.length == 1+budget ws && readWeights best == some (ws,[]) do
            throw <| IO.userError "bank readback"
          if size a ws < size b ws then wins := wins+1
          if size a ws == size b ws then ties := ties+1
          hits := hits+1
    unless hits == 2550 && ties == hits do throw <| IO.userError "rotation results"
    IO.println s!"{hits} rotations, {wins} strict bank wins and {ties} ties with training"
  | _ => throw <| IO.userError "use BankStudy [one|four|source]"
