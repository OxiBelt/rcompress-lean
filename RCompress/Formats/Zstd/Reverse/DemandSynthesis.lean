import RCompress.Formats.Zstd.Reverse.LastSubstitution

namespace RCompress.Zstd.Backward.Short
open LZ RCompress.Zstd.Backward.Cost

def identity (q : Cube) :=
  if equalBound q.first q.second then Link.firstPair
  else if equalBound q.second q.third then .lastPair
  else if q.first.isSome then .firstPair
  else if q.second.isSome then .lastPair
  else if q.third.isSome then .minus
  else .same

def choose (q : Cube) (k : Link) := if k = .same then identity q else k

def build (q : Cube) (k : Link) :=
  let path := finish q (choose q k)
  if extra q k = 0 then path else (Token.lit 0,0)::path

theorem possible (q : Cube) : Bound q (identity q) := by
  rw [identity]
  split
  next h => exact (Bool.and_eq_true_iff.mp h).1
  split
  next h => exact (Bool.and_eq_true_iff.mp h).1
  split
  · assumption
  split
  · assumption
  split
  · assumption
  next =>
    change q = Backward.any
    cases q;unfold Backward.any
    simp_all

theorem free_case (q : Cube) (zero : extra q .same = 0) :
    normalize q (identity q) = .same := by
  rw [identity]
  split
  next h =>
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
    cases q
    simp only at eq
    simp [normalize,derive,eq]
  next a =>
    split
    next h =>
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      cases q
      simp only at eq
      simp [normalize,derive,eq]
    next b =>
      have vacant : slots q = 0 := by
        simp [extra,adjacent,a,b] at zero
        omega
      have no (v : Option Nat) (h : bit v = 0) : v.isSome = false := by
        cases v <;> simp [bit] at *
      unfold slots at vacant
      simp [no q.first (by omega),no q.second (by omega),no q.third (by omega),normalize]

variable {q : Cube} {k : Link}

theorem chosen (ok : Kinded q k) : Bound q (choose q k) := by
  cases k with
  | same => exact possible _
  | firstPair | lastPair => exact ok.1
  | minus => exact ok

theorem restores (ok : Kinded q k) : compile (build q k) = some (q,k) := by
  have emitted := result (chosen ok)
  rw [build]
  split
  next none =>
    rw [emitted,choose]
    split
    next same =>
      subst k;rw [free_case _ none]
    next => rw [Alphabet.stable ok]
  next add =>
    have same : k = .same := by
      by_cases eq : k = .same
      · exact eq
      · simp [extra,eq] at add
    exact (unify _ _ emitted).trans (by rw [same])

theorem exact (ok : Kinded q k) : Uses (build q k) (slots q) (extra q k) := by
  have price := priced (chosen ok)
  rw [build]
  split
  next nothing => rw [nothing];exact price
  next some =>
    have one : extra q k = 1 := by unfold extra at *; split at some <;> simp_all
    rw [one]
    exact lit price

theorem allowed {p : Nat → Prop} (fields : q.Inside p) (ok : Kinded q k) :
    Construct.allowed p (build q k) := by
  have base := supported fields (chosen ok)
  rw [build]
  split
  · exact base
  · exact List.forall_mem_cons.mpr ⟨trivial,base⟩

end RCompress.Zstd.Backward.Short
