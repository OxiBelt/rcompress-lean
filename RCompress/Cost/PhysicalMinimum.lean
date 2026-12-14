import RCompress.Experiments.ProbeClient

namespace RCompress.Shared.Group.Physical
open Brotli Retention Common Real

/-- The first file cannot be consulted again. Both functions are
    free to specialize to this particular standard and dictionary.
    The next input is a complete ordinary or extended data stream. -/
def Correct (s : Standard) {n : Nat} (store : Input → BitVec n)
    (resume : BitVec n → Input → Nat) :=
  ∀ x y b, Group.plan s true (files d).put [x,y] = some b →
    resume (store x) y = optimalCut d b.clients

theorem minimum (s : Standard) {n : Nat} (store : Input → BitVec n)
    (resume : BitVec n → Input → Nat) (ok : Correct s store resume) :
    68 ≤ n := by
  let code (v : Witness.Family) := (store (input v)).toNat
  have unique : ∀ v u, code v = code u → v = u := by
    intro v u eq
    have same : store (input v) = store (input u) := BitVec.eq_of_toNat_eq eq
    apply Witness.distinct
    intro c _
    by_cases le : c ≤ threshold
    · obtain ⟨x,a,hx⟩ := probed s v le
      obtain ⟨y,b,hy⟩ := probed s u le
      change Supports d c [Witness.sample v] ↔ Supports d c [Witness.sample u]
      rw [← hx,← hy,← ok _ _ _ a,← ok _ _ _ b,same]
    · have after (w : Witness.Family) : Witness.cut w < c := by
        have hi := w.2.isLt
        unfold Witness.count at hi
        unfold threshold at le
        unfold Witness.cut
        omega
      rw [Witness.distinguish,Witness.distinguish]
      have := after v
      have := after u
      simp [show c ≠ 0 by omega,show c ≠ Witness.cut v by omega,
        show c ≠ Witness.cut u by omega,show ¬ c < Witness.cut v by omega,
        show ¬ c < Witness.cut u by omega]
  have required : Witness.population.count ≤ 2^n :=
    Witness.population.minimum code unique _ (fun v => (store (input v)).isLt)
  by_cases small : n ≤ 67
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    have := Witness.size_bound;omega
  · omega

end RCompress.Shared.Group.Physical
