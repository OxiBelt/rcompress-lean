import RCompress.Core.ScanBind

namespace RCompress.Wire.Scanner
variable {α : Type}

/-- Only incomplete fixed fields are retained. -/
structure Shelf (n : Nat) where
  rev : Bytes
  short : rev.length < n

def stage (n : Nat) (f : Bytes → Option α) (rev : Bytes) : Gate (Shelf n) α :=
  if h : rev.length < n then .need ⟨rev,h⟩ else
    match f rev.reverse with
    | some x => .accept x
    | none => .reject

def fixed (n : Nat) (f : Bytes → Option α) : Scanner (Shelf n) α where
  start := stage n f []
  next s b := stage n f (b::s.rev)

theorem collected (n : Nat) (f : Bytes → Option α) (rev xs : Bytes) (le : rev.length ≤ n) :
    (fixed n f).fromState (stage n f rev) xs =
    if n-rev.length ≤ xs.length then
      (f (rev.reverse ++ xs.take (n-rev.length))).map (·,xs.drop (n-rev.length))
    else none := by
  induction xs generalizing rev with
  | nil =>
    rw [stage]
    split
    next short => rw [ite_eq_right (by simp;omega : ¬n-rev.length ≤ ([] : Bytes).length)];rfl
    next full =>
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ rev.length)]
      cases v : f rev.reverse <;> simp [accept_eq,reject_eq,v]
  | cons b bs ih =>
    by_cases ready : rev.length < n
    · rw [stage,dite_eq_left ready,need_eq]
      change (fixed n f).fromState (stage n f (b::rev)) bs = _
      have h : (b::rev).length ≤ n := by simp;omega
      rw [ih _ h,show n-rev.length = n-(b::rev).length+1 by simp;omega]
      simp [List.append_assoc]
    · rw [stage,dite_eq_right ready,Nat.sub_eq_zero_of_le (by omega : n ≤ rev.length)]
      cases v : f rev.reverse <;> simp [accept_eq,reject_eq,v]

theorem read_fixed (n : Nat) (f : Bytes → Option α) (xs : Bytes) :
    (fixed n f).read xs = if n ≤ xs.length then (f (xs.take n)).map (·,xs.drop n) else none := by
  change (fixed n f).fromState (stage n f []) xs = _
  rw [collected _ _ _ _ (by simp)];simp

theorem fixed_iff {n : Nat} {f : Bytes → Option α} {xs tail : Bytes} {x : α} :
    (fixed n f).read xs = some (x,tail) ↔
      ∃ pre, pre.length = n ∧ f pre = some x ∧ xs = pre++tail := by
  rw [read_fixed]
  constructor
  · intro hit
    split at hit
    next enough =>
      obtain ⟨_,ok,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact ⟨_,by rw [List.length_take];omega,ok,(List.take_append_drop ..).symm⟩
    next => contradiction
  · rintro ⟨pre,rfl,hit,rfl⟩
    simp [hit]

def expect (n : Nat) (target : Bytes) : Scanner (Shelf n) Unit :=
  fixed n (fun xs => if xs = target then some () else none)

theorem expect_iff {n : Nat} {target xs tail : Bytes} (sz : target.length = n) :
    (expect n target).read xs = some ((),tail) ↔ xs = target++tail := by
  simp [expect,fixed_iff];grind

end RCompress.Wire.Scanner
