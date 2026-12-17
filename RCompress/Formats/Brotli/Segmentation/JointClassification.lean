import RCompress.Formats.Brotli.Segmentation.CyclicOrder

namespace RCompress.Brotli.Segment

namespace Joint

def PairAt (p n a b : Nat) :=
  ∃ xs : Bytes, xs.length = n ∧ summary (.shift p) xs = a ∧ summary .ferment xs = b

theorem sameClock {n : Nat} (long : 25 ≤ n) : front n = timed n := by
  have small := (orientationCheck.2.1 ⟨(n-25)%12,by omega⟩)
  dsimp only at small
  rw [repeating n long,small]
  have x : (25+(n-25)%12)%3 = n%3 := by omega
  have y : (25+(n-25)%12)%4 = n%4 := by omega
  unfold timed oriented
  rw [x,y]

theorem atCode {n a b : Nat} (p : Nat) (bound : b < 27) :
    PairAt p n a b ↔ Reached n (join a b) := by
  constructor
  · rintro ⟨xs,len,rfl,rfl⟩
    exact ⟨xs,len,split xs p⟩
  · rintro ⟨xs,len,eq⟩
    refine ⟨xs,len,?_,?_⟩
    · rw [← left xs p,eq,join,Nat.add_mul_div_left _ _ (by decide : 0 < 27),
        Nat.div_eq_of_lt bound,Nat.zero_add]
    · rw [← right xs,eq,join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]

theorem fixed {n a b : Nat} (p : Nat) (long : 25 ≤ n) (u : a < 256) (v : b < 27) :
    PairAt p n a b ↔
      (collision 4 a ∧ collision 3 b) ∨
      (descents a ≤ 1 ∧ (collision 4 a ∨ a = turn 4 (n%4))) ∧ b = turn 3 (n%3) := by
  rw [atCode p v,← frontier,sameClock long,timed,interior,Nat.testBit_or,Bool.or_eq_true,
    boxAt _ _ u v,boxAt _ _ u v]
  simp only [oriented,cyclic,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]

theorem unrestricted {a b : Nat} (p : Nat) (u : a < 256) (v : b < 27) :
    (∃ n, PairAt p n a b) ↔
      (collision 4 a ∧ collision 3 b) ∨ descents a ≤ 1 ∧ rotation 3 b := by
  have eq : (∃ n, PairAt p n a b) ↔ join a b ∈ union 18 := by
    rw [existsByteWord]
    constructor
    · rintro ⟨n,xs,_,rfl,rfl⟩;exact ⟨_,split xs p⟩
    · rintro ⟨xs,h⟩;exact ⟨_,(atCode p v).mpr ⟨xs,rfl,h⟩⟩
  have low : join a b < cap := by unfold join cap;omega
  rw [eq,union,supportExact,and_iff_right low,orientationCheck.1,globalMask,interior,
    Nat.testBit_or,Bool.or_eq_true,boxAt _ _ u v,boxAt _ _ u v]
  simp [cyclic]

end Joint

end RCompress.Brotli.Segment
