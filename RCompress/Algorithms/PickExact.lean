import RCompress.Algorithms.PickPattern

namespace RCompress.Adler.Recover

variable {js : List Nat} {p : Pattern} {n : Nat}

theorem fits (js : List Nat) : Fits js (choose js) := by
  rw [choose];split
  next p hit => exact (wide hit).1
  next =>
    split
    next j hit => exact pair hit
    next =>
      cases js with
      | nil => trivial
      | cons => exact List.mem_cons_self

theorem maximal (valid : Fits js p) : p.positions.length ≤ (choose js).positions.length := by
  rw [choose];split
  next full =>
    rw [(wide full).2]
    cases p <;> simp [Pattern.positions]
  next no =>
    have short : p.positions.length ≤ 2 := by
      cases p with
      | wide j i => exact False.elim (miss no j i valid)
      | _ => simp [Pattern.positions]
    split
    next => exact short
    next lonely =>
      cases p with
      | plain => exact Nat.zero_le _
      | single j =>
        cases js with
        | nil => exact False.elim (List.not_mem_nil valid)
        | cons => exact Nat.le_refl _
      | adjacent j => exact False.elim (noPair lonely j valid)
      | wide j i => exact False.elim (miss no j i valid)

theorem Fits.selected (valid : Fits js p) : p.positions ⊆ js := by
  cases p <;> simp only [Fits,Pattern.positions] at * <;> grind

theorem Fits.live (valid : Fits js p) (range : ∀ j ∈ js, j < n) : p.OK n := by
  cases p <;> simp only [Fits,Pattern.OK] at * <;> grind

theorem subset (js : List Nat) : (choose js).positions ⊆ js := (fits js).selected

theorem restore {h : Bytes} (range : ∀ j ∈ js, j < h.length) :
    (choose js).patch ((choose js).mask h) (digest h) = h :=
  Pattern.restores ((fits js).live range)

end RCompress.Adler.Recover
