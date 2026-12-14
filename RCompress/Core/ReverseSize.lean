import RCompress.Core.TinyVarint

namespace RCompress.Wire.Varint.Tiny

/-- After a redundant terminal zero, skip the continuation bytes
    with zero data until the one carrying the known low digit. -/
def scan (x : Nat) : Nat → Bytes → Option Nat
  | 0,_ | _,[] => none
  | k+1,b::bs =>
    if b = high x then some 1 else
    if b = 128 then (scan x k bs).map (·+1) else none

def lengthAt (x : Nat) : Bytes → Option Nat
  | [] => none
  | b::bs =>
    if b = low x then some 1 else
    if b = 0 then (scan x 8 bs).map (·+1) else none

variable {x k n : Nat} {xs : Bytes}

theorem nonzero (pos : 0 < x) (small : x < 128) :
    low x ≠ 0 ∧ high x ≠ 128 := by
  constructor
  · intro e
    have eq := low_value small
    rw [e,show (0 : UInt8).toNat = 0 by rfl] at eq;omega
  · intro e
    have eq := high_value small
    rw [e,show (128 : UInt8).toNat = 128 by rfl] at eq;omega

theorem scan_iff (diff : high x ≠ 128) :
    scan x k xs = some n ↔
      ∃ j tail, j < k ∧ n = j+1 ∧ xs = List.replicate j 128 ++ (high x::tail) := by
  constructor
  · intro got
    induction k generalizing xs n with
    | zero => contradiction
    | succ k ih =>
      cases xs with
      | nil => contradiction
      | cons b bs =>
        rw [scan] at got
        split at got
        next yes =>
          cases got;subst b
          exact ⟨0,bs,by omega,rfl,rfl⟩
        next no =>
          split at got
          next again =>
            subst b
            obtain ⟨m,hit,rfl⟩ := Option.map_eq_some_iff.mp got
            obtain ⟨j,tail,le,rfl,rfl⟩ := ih hit
            exact ⟨j+1,tail,by omega,rfl,by rw [List.replicate_succ];rfl⟩
          next => contradiction
  · rintro ⟨j,tail,le,rfl,rfl⟩
    induction j generalizing k with
    | zero =>
      cases k with
      | zero => contradiction
      | succ => simp [scan]
    | succ j ih =>
      cases k with
      | zero => contradiction
      | succ k =>
        rw [List.replicate_succ,List.cons_append,scan,ite_eq_right (Ne.symm diff),ite_eq_left rfl,
          ih (by omega)]
        rfl

theorem reverse_iff (pos : 0 < x) (small : x < 128) :
    lengthAt x xs = some n ↔
      ∃ fieldBytes tail, field.accepts x fieldBytes ∧
        n = fieldBytes.length ∧ xs = fieldBytes.reverse++tail := by
  obtain ⟨lo,hi⟩ := nonzero pos small
  constructor
  · intro got
    cases xs with
    | nil => contradiction
    | cons b bs =>
      rw [lengthAt] at got
      split at got
      next yes =>
        cases got;subst b
        exact ⟨[low x],bs,⟨(types small).mpr (Or.inl rfl),by simp⟩,rfl,rfl⟩
      next no =>
        split at got
        next zero =>
          subst b
          obtain ⟨m,run,rfl⟩ := Option.map_eq_some_iff.mp got
          obtain ⟨j,rest,le,rfl,rfl⟩ := (scan_iff hi).mp run
          exact ⟨_,rest,⟨(types small).mpr (Or.inr ⟨j,rfl⟩),by simp;omega⟩,
            by simp,by simp⟩
        next => contradiction
  · rintro ⟨bs,tail,⟨ok,cap⟩,rfl,rfl⟩
    rcases (types small).mp ok with rfl|⟨j,rfl⟩
    · simp [lengthAt]
    · simp at cap
      have read := (scan_iff hi (k := 8)
        (xs := List.replicate j 128++(high x::tail)) (n := j+1)).mpr ⟨j,tail,by omega,rfl,rfl⟩
      simp [lengthAt,Ne.symm lo,read]

end RCompress.Wire.Varint.Tiny
