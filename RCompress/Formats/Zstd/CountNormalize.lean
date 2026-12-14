import RCompress.Cost.SequenceCountSize

namespace RCompress.Zstd.Seq.Count
open Wire

/-- At most two bytes are inspected. The suffix is shared. -/
def shrink (p : Rule) (xs : Bytes) : Bytes :=
  match xs with
  | 128::y::ys =>
    if y.toNat < 128 ∧ (0 < y.toNat ∨ p = Rule.numeric) then y::ys else xs
  | _ => xs

variable {p : Rule} {n : Nat} {xs tail : Bytes}

theorem wide_read (ok : Long p n) (tail : Bytes) :
    read p (wide n++tail) = some (n,tail) :=
  exact.mpr ⟨_,alias_iff.mpr ⟨by have := ok.1;omega,Or.inr ⟨ok,rfl⟩⟩,rfl⟩

theorem wide_case (ok : Long p n) (tail : Bytes) :
    shrink p (wide n++tail) = writeAmount n++tail := by
  have lt := ok.1
  simp [wide,shrink,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega : n < 256),lt,ok.2,
    writeAmount,unitField (by omega : n < 256)]

theorem triggered (different : shrink p xs ≠ xs) :
    ∃ y ys, Long p y ∧ xs = wide y++ys := by
  unfold shrink at different
  split at different
  next y ys =>
    split at different
    next yes => exact ⟨_,ys,yes,by simp [wide]⟩
    next => contradiction
  next => contradiction

theorem canonical (fit : n < 98048) (p : Rule) (tail : Bytes) :
    shrink p (writeAmount n++tail) = writeAmount n++tail := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨y,ys,ok,eq⟩ := triggered ne
  have h : read p (writeAmount n++tail) = some (n,tail) :=
    exact.mpr ⟨_,Or.inl (amount_spec fit),rfl⟩
  rw [eq,wide_read ok] at h
  cases h
  have size := congrArg List.length eq
  simp [wide,Quotient.amount_eq,Quotient.amount,ok.1] at size
  omega

theorem rewrite (hit : read p xs = some (n,tail)) :
    shrink p xs = writeAmount n++tail := by
  obtain ⟨_,good,rfl⟩ := exact.mp hit
  obtain ⟨fit,rfl|⟨long,rfl⟩⟩ := normal good
  · exact canonical fit p tail
  · exact wide_case long tail

theorem preserve (p : Rule) (xs : Bytes) :
    readAmount (shrink p xs) = read p xs := by
  cases hit : read p xs with
  | some r =>
    obtain ⟨n,tail⟩ := r
    obtain ⟨_,ok,_⟩ := exact.mp hit
    rw [rewrite hit,(amount_spec (normal ok).1).read]
  | none =>
    have same : shrink p xs = xs := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨_,_,ok,rfl⟩ := triggered diff
      rw [wide_read ok] at hit
      contradiction
    rw [same]
    cases h : readAmount xs with
    | none => rfl
    | some r =>
      have := (relation (p := p) (n := r.1) (tail := r.2) (xs := xs)).mpr (Or.inl h)
      rw [hit] at this
      contradiction

theorem idempotent (p q : Rule) (xs : Bytes) (fit : (read p xs).isSome = true) :
    shrink q (shrink p xs) = shrink p xs := by
  obtain ⟨⟨n,tail⟩,hit⟩ := Option.isSome_iff_exists.mp fit
  obtain ⟨_,ok,_⟩ := exact.mp hit
  rw [rewrite hit,canonical (normal ok).1]

theorem length (p : Rule) (xs : Bytes) :
    (shrink p xs).length ≤ xs.length ∧ xs.length ≤ (shrink p xs).length+1 := by
  unfold shrink
  split <;> first | exact ⟨Nat.le_refl _,Nat.le_succ _⟩ | (split <;> simp)

end RCompress.Zstd.Seq.Count
