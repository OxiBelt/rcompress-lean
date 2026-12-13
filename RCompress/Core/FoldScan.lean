import RCompress.Core.FixedScan

namespace RCompress.Wire.Scanner

variable {α : Type} {cap : Nat}

/-- The count in a pending state describes the number still needed
    after the next byte. Zero requested bytes accept immediately. -/
def pending (n : Nat) (a : α) (le : n ≤ cap) : Gate (Fin cap × α) α :=
  if h : n = 0 then .accept a else .need (⟨n-1,by omega⟩,a)

def counted (f : α → UInt8 → α) (n : Nat) (a : α) (le : n ≤ cap) :
    Scanner (Fin cap × α) α where
  start := pending n a le
  next x b := pending x.1.val (f x.2 b) (Nat.le_of_lt x.1.isLt)

theorem count_from (f : α → UInt8 → α) (n : Nat) (a : α) (le : n ≤ cap)
    (m : Nat) (v : α) (bound : m ≤ cap) (xs : Bytes) :
    (counted f n a le).fromState (pending m v bound) xs =
    if m ≤ xs.length then some ((xs.take m).foldl f v,xs.drop m) else none := by
  induction m generalizing v xs with
  | zero => simp [pending,accept_eq]
  | succ m ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change (counted f n a le).fromState (pending m (f v x) (by omega)) xs = _
      rw [ih];simp

theorem count_iff {f : α → UInt8 → α} {n : Nat} {a y : α} {le : n ≤ cap} {xs r : Bytes} :
    (counted f n a le).read xs = some (y,r) ↔
      ∃ front, front.length = n ∧ y = front.foldl f a ∧ xs = front++r := by
  rw [read]
  change (counted f n a le).fromState (pending n a le) xs = some (y,r) ↔ _
  rw [count_from]
  constructor
  · intro hit
    split at hit
    next yes =>
      cases hit
      exact ⟨_,by rw [List.length_take];omega,rfl,(List.take_append_drop ..).symm⟩
    next => contradiction
  · rintro ⟨front,rfl,rfl,rfl⟩;simp

def throughZero (f : α → UInt8 → α) (a : α) : Scanner α α where
  start := .need a
  next v b := if b = 0 then .accept (f v b) else .need (f v b)

theorem zero_from {f : α → UInt8 → α} {a y v : α} {xs rest : Bytes} :
    (throughZero f a).fromState (.need v) xs = some (y,rest) ↔
    ∃ data : Bytes, 0 ∉ data ∧ y = (data++[0]).foldl f v ∧ xs = data++(0::rest) := by
  induction xs generalizing v with
  | nil => simp [fromState,feed,finish]
  | cons b xs ih =>
    rw [need_eq]
    by_cases zero : b = 0
    · subst b
      change (throughZero f a).fromState (.accept (f v 0)) xs = some _ ↔ _
      rw [accept_eq]
      constructor
      · intro hit;cases hit;exact ⟨[],by simp,rfl,rfl⟩
      · rintro ⟨data,ok,rfl,eq⟩
        cases data with
        | nil => simp_all
        | cons => simp at eq;obtain ⟨rfl,_⟩ := eq;simp at ok
    · have step : (throughZero f a).next v b = .need (f v b) := by simp [throughZero,zero]
      rw [step,ih]
      constructor
      · rintro ⟨data,ok,rfl,rfl⟩
        exact ⟨b::data,by simp [ok,Ne.symm zero],rfl,rfl⟩
      · rintro ⟨data,ok,rfl,eq⟩
        cases data with
        | nil => simp [zero] at eq
        | cons d ds =>
          simp only [List.cons_append,List.cons.injEq] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact ⟨ds,fun h => ok (List.mem_cons_of_mem _ h),rfl,rfl⟩

end RCompress.Wire.Scanner
