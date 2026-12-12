import RCompress.Spec.LZ

/-!
Static word transforms. The two RFCs use different operation numbers,
mapped to the same internal type here. Shift operations preserve the
non-payload bits even for unconventional continuation bytes.
-/
namespace RCompress.Brotli

inductive Rewrite where
  | ferment
  | shift (param : Nat)
  deriving DecidableEq, Repr, BEq

inductive Action where
  | identity
  | omitFirst (count : Nat)
  | omitLast (count : Nat)
  | first (op : Rewrite)
  | all (op : Rewrite)
  deriving DecidableEq, Repr, BEq

structure Transform where
  lead : Bytes
  op : Action
  trail : Bytes
  deriving DecidableEq, Repr, BEq

def appendixAction (x : Nat) : Option Action :=
  if x = 0 then some .identity
  else if x = 1 then some (.first .ferment)
  else if x = 2 then some (.all .ferment)
  else if x ≤ 11 then some (.omitFirst (x-2))
  else if x ≤ 20 then some (.omitLast (x-11))
  else none

def sharedAction (x param : Nat) : Option Action :=
  if x ≤ 20 ∧ param ≠ 0 then none
  else if x = 0 then some .identity
  else if x ≤ 9 then some (.omitLast x)
  else if x = 10 then some (.first .ferment)
  else if x = 11 then some (.all .ferment)
  else if x ≤ 20 then some (.omitFirst (x-11))
  else if x = 21 then some (.first (.shift param))
  else if x = 22 then some (.all (.shift param))
  else none

def Rewrite.unit (op : Rewrite) (b : UInt8) : Nat :=
  match op with
  | .ferment => if b < 192 then 1 else if b < 224 then 2 else 3
  | .shift _ =>
    if b < 192 then 1 else if b < 224 then 2 else if b < 240 then 3 else if b < 248 then 4 else 1

theorem Rewrite.unit_bounds (op : Rewrite) (b : UInt8) :
    1 ≤ op.unit b ∧ op.unit b ≤ 4 := by
  cases op <;> simp only [unit] <;> (repeat' first | omega | split)

def addend (p : Nat) := if p ≥ 32768 then p + 0xff0000 else p

/-- Replace only the low bits. The radix is a power of two in each use. -/
def merge (b : UInt8) (radix n : Nat) := UInt8.ofNat (b.toNat / radix * radix + n % radix)

def shifted (p : Nat) : Bytes → Bytes
  | [x] => if x < 128 then [merge x 128 (x.toNat + addend p)] else [x]
  | [x,y] =>
    let n := (x.toNat%32)*64 + y.toNat%64 + addend p
    [merge x 32 (n/64),merge y 64 n]
  | [x,y,z] =>
    let n := (x.toNat%16)*4096 + (y.toNat%64)*64 + z.toNat%64 + addend p
    [merge x 16 (n/4096),merge y 64 (n/64),merge z 64 n]
  | [x,y,z,u] =>
    let n := (x.toNat%8)*262144 + (y.toNat%64)*4096 + (z.toNat%64)*64 + u.toNat%64 + addend p
    [merge x 8 (n/262144),merge y 64 (n/4096),merge z 64 (n/64),merge u 64 n]
  | xs => xs

def fermented : Bytes → Bytes
  | [x] => [if 97 ≤ x ∧ x ≤ 122 then x ^^^ 32 else x]
  | [x,y] => [x,y ^^^ 32]
  | [x,y,z] => [x,y,z ^^^ 5]
  | xs => xs

def change (op : Rewrite) (xs : Bytes) :=
  match op with
  | .ferment => fermented xs
  | .shift p => shifted p xs

theorem change_length (op : Rewrite) (xs : Bytes) : (change op xs).length = xs.length := by
  cases op with
  | ferment => unfold change; simp only; unfold fermented; split <;> rfl
  | shift =>
    simp only [change]
    unfold shifted
    split <;> first | rfl | (split <;> rfl)

/-- Incomplete final units are copied verbatim. -/
def applyUnits (op : Rewrite) (all : Bool) (xs : Bytes) : Bytes :=
  if xs = [] then []
  else
    let k := op.unit (xs.headD 0)
    let part := xs.take k
    if part.length = k then
      change op part ++ if all then applyUnits op all (xs.drop k) else xs.drop k
    else part
termination_by xs.length
decreasing_by
  have := op.unit_bounds (xs.headD 0)
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  rw [List.length_drop]
  omega

theorem units_length (op : Rewrite) (all : Bool) (xs : Bytes) :
    (applyUnits op all xs).length = xs.length := by
  induction e : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    rw [applyUnits]
    split
    next eq => subst xs;exact e
    next ne =>
      have unit := op.unit_bounds (xs.headD 0)
      have pos := List.length_pos_iff.mpr ne
      have less : (xs.drop (op.unit (xs.headD 0))).length < n := by rw [List.length_drop]; omega
      dsimp only
      by_cases good : (xs.take (op.unit (xs.headD 0))).length = op.unit (xs.headD 0)
      · rw [ite_eq_left good, List.length_append,change_length]
        split
        · rw [ih _ less _ rfl,List.length_drop,List.length_take]; omega
        · rw [List.length_drop,List.length_take]; omega
      · rw [ite_eq_right good]
        rw [List.length_take] at good ⊢
        omega

def Action.run (op : Action) (xs : Bytes) :=
  match op with
  | .identity => xs
  | .omitFirst k => xs.drop k
  | .omitLast k => xs.take (xs.length-k)
  | .first f => applyUnits f false xs
  | .all f => applyUnits f true xs

def Transform.run (t : Transform) (xs : Bytes) := t.lead ++ t.op.run xs ++ t.trail

theorem Action.bound (op : Action) (xs : Bytes) : (op.run xs).length ≤ xs.length := by
  cases op <;> simp [run,units_length] <;> omega

theorem Transform.bound (t : Transform) (xs : Bytes) :
    (t.run xs).length ≤ t.lead.length + xs.length + t.trail.length := by
  simp only [run,List.length_append]
  have := t.op.bound xs
  omega

end RCompress.Brotli
