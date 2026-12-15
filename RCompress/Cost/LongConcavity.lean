import RCompress.Cost.LongGradient

namespace RCompress.Deflate.Describe.Number.Cache

theorem shape {r s d : Nat} (a : r ≤ 7) (b : s ≤ 7) (e : d ≤ 7) (n : Nat) :
    Regular n 1 (ask r s d n) := by
  constructor
  · intro x got
    obtain ⟨c,ok,eq⟩ := ((specification _ _ _ _ (Nat.zero_le _)).mp got).1
    have le := base_limit a b e ok
    change shortPrice (Joint.repeated r s 0 d) 0 c + c.t*7 = x at eq
    omega
  · intro i lo hi
    by_cases small : n < 11
    · rw [constant small hi (by decide : 1 ≤ 7)]
    · obtain ⟨_,left⟩ := available r s d (by omega : 11 ≤ n) lo hi
      obtain ⟨_,right⟩ := available r s d (by omega : 11 ≤ n) (by decide : 0 < 1) (by decide)
      rw [left,right];rfl
  · intro i lo hi x y hx hy
    exact rise lo ((specification _ _ _ _ (by omega)).mp hx)
      ((specification _ _ _ _ (by omega)).mp hy)
  · intro x y hx hy
    exact slope a b e ((specification _ _ _ _ (by decide)).mp hx)
      ((specification _ _ _ _ (by decide)).mp hy)
  · intro i lo hi x y z hx hy hz
    exact concavity lo ((specification _ _ _ _ (by omega)).mp hx)
      ((specification _ _ _ _ (by omega)).mp hy)
      ((specification _ _ _ _ (by omega)).mp hz)

theorem congr {w z : Nat} {f g : Curve} (ok : Regular w z f) (same : ∀ i ≤ 7, f i = g i) :
    Regular w z g := by
  constructor
  · intro a h;exact ok.absent a (by rw [same _ (by decide)];exact h)
  · intro i lo hi;rw [← same _ hi,← same _ (by decide)];exact ok.uniform i lo hi
  · intro i lo hi a b;rw [← same i (by omega),← same (i+1) (by omega)]
    exact ok.increasing i lo hi a b
  · intro a b;rw [← same 1 (by decide),← same 2 (by decide)];exact ok.first a b
  · intro i lo hi a b c;rw [← same i (by omega),← same (i+1) (by omega),← same (i+2) (by omega)]
    exact ok.concave i lo hi a b c

end RCompress.Deflate.Describe.Number.Cache
