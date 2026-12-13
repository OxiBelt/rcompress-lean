import RCompress.Cost.CutoffWork

namespace RCompress.Brotli.Distances

/-- A conservative experimental alternative. Keep whole groups of
    postfix symbols only. No normative requirement to do so. -/
def rounded (p : Distances) (bits : Nat) :=
  p.cutoff bits - (p.cutoff bits - p.afterDirect) % p.scale

theorem subset {p : Distances} {bits i : Nat} (ok : p.Physical) (size : 13 ≤ bits)
    (hit : i < p.rounded bits) : p.legalAt bits i :=
  (legal_cut ok size).mpr (Nat.lt_of_lt_of_le hit (Nat.sub_le ..))

theorem clipping (p : Distances) (bits : Nat) :
    p.cutoff bits - p.rounded bits < p.scale := by
  have inside := Nat.mod_lt (p.cutoff bits-p.afterDirect) (show 0 < p.scale from Nat.two_pow_pos _)
  unfold rounded;omega

/-- Exactly one of the 64 parameter pairs has a partial final band
    in either standard word-size profile. -/
theorem only_partial (i j : Nat) (p : i < 4) (d : j < 16) :
    let q := Peak.params i j
    q.rounded 31 + (if i = 3 ∧ j = 4 then 4 else 0) = q.cutoff 31 ∧
    q.rounded 63 + (if i = 3 ∧ j = 4 then 4 else 0) = q.cutoff 63 := by
  have cases : ∀ a : Fin 4, ∀ b : Fin 16,
      let t := Peak.params a.val b.val
      t.rounded 31 + (if a.val = 3 ∧ b.val = 4 then 4 else 0) = t.cutoff 31 ∧
      t.rounded 63 + (if a.val = 3 ∧ b.val = 4 then 4 else 0) = t.cutoff 63 := by
    decide +kernel
  exact cases ⟨i,p⟩ ⟨j,d⟩

end RCompress.Brotli.Distances
