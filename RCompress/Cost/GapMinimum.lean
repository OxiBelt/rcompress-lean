import RCompress.Cost.GapAnchor
import RCompress.Core.Numbering

namespace RCompress.Brotli.Common.Anchor

/-- Under 10..62 WBITS, a positive change can originate at
    10..61. Exponent 62 has no larger target. -/
def Valid : Anchor → Prop
  | .atLevel i => 10 ≤ i ∧ i ≤ 61
  | _ => True

def number : Anchor → Nat
  | .blocked => 0
  | .free => 1
  | .atLevel i => i-8

def restore (k : Nat) :=
  if k = 0 then blocked else if k = 1 then free else atLevel (k+8)

theorem lower {x : Anchor} (ok : x.Valid) : x.number < 54 ∧ restore x.number = x := by
  cases x with
  | blocked | free => decide
  | atLevel i =>
    change 10 ≤ i ∧ i ≤ 61 at ok
    simp only [number,restore,show i-8 ≠ 0 by omega,show i-8 ≠ 1 by omega,
      ↓reduceIte,show i-8+8 = i by omega]
    exact ⟨by omega,True.intro⟩

theorem fill {k : Nat} (lt : k < 54) : (restore k).Valid ∧ (restore k).number = k := by
  unfold restore
  split
  · subst k;exact ⟨True.intro,rfl⟩
  split
  · subst k;exact ⟨True.intro,rfl⟩
  · simp only [Valid,number];omega

def numbering : Numbering {x : Anchor // x.Valid} where
  count := 54
  positive := by decide
  rank x := x.val.number
  unrank k := ⟨_,(fill (Nat.mod_lt k (show 0 < 54 by decide))).1⟩
  bound x := (lower x.property).1
  decode x := by
    apply Subtype.ext
    dsimp only
    rw [Nat.mod_eq_of_lt (lower x.property).1]
    exact (lower x.property).2
  encode k lt := by
    dsimp only
    rw [Nat.mod_eq_of_lt lt]
    exact (fill lt).2

/-- It suffices to test cuts up to the half-range. -/
theorem distinguish {x y : Anchor} (left : x.Valid) (right : y.Valid)
    (eq : ∀ c, 0 < c → c ≤ 2^61 → x.accepts c = y.accepts c) : x = y := by
  have atLevelTest {i : Nat} (ok : (atLevel i).Valid) :
      (atLevel i).accepts 1 = false ∧ (atLevel i).accepts (2^i) = true ∧ 2^i ≤ 2^61 := by
    obtain ⟨lo,hi⟩ := ok
    have big : 1024 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    refine ⟨?_,(decide_gap (Nat.two_pow_pos i)).mpr (first i),
      Nat.pow_le_pow_right (by decide) hi⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    have gap : Gap i 1 := (decide_gap (by decide)).mp yes
    have := floor (by decide : 0 < 1) gap
    omega
  have base := eq 1 (by decide) (by decide)
  cases x <;> cases y
  case atLevel.atLevel i j =>
    obtain ⟨_,yes,small⟩ := atLevelTest left
    have msg := eq (2^i) (Nat.two_pow_pos i) small
    rw [yes] at msg
    exact congrArg atLevel (disjoint (Nat.two_pow_pos i) (first i)
      ((decide_gap (Nat.two_pow_pos i)).mp msg.symm))
  case atLevel.free => rw [(atLevelTest left).1] at base;contradiction
  case free.atLevel => rw [(atLevelTest right).1] at base;contradiction
  case atLevel.blocked =>
    obtain ⟨_,on,small⟩ := atLevelTest left
    have test := eq _ (Nat.two_pow_pos _) small
    rw [on] at test;contradiction
  case blocked.atLevel =>
    obtain ⟨_,on,small⟩ := atLevelTest right
    have test := eq _ (Nat.two_pow_pos _) small
    rw [on] at test;contradiction
  all_goals first | rfl | contradiction

theorem minimum {n : Nat} (store : Anchor → BitVec n)
    (preserved : ∀ x y, x.Valid → y.Valid → store x = store y →
      ∀ c, 0 < c → c ≤ 2^61 → x.accepts c = y.accepts c) : 6 ≤ n := by
  have lower : 54 ≤ 2^n := numbering.minimum (fun x => (store x.val).toNat)
    (fun x y eq => Subtype.ext (distinguish x.property y.property
      (preserved _ _ x.property y.property (BitVec.eq_of_toNat_eq eq))))
    _ (fun x => (store x.val).isLt)
  by_cases small : n ≤ 5
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small;omega
  · omega

end RCompress.Brotli.Common.Anchor
