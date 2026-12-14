import RCompress.Cost.CommonCuts
import RCompress.Cost.GapList

namespace RCompress.Brotli.Common

def Anchor.last (n : Nat) : Anchor → Nat
  | .free => n
  | .atLevel i => greatest i n
  | .blocked => 0

def Test.last (x : Test) :=
  if x.admit x.cap then x.cap else x.interior.last (x.cap-1)

theorem Anchor.maximum (x : Anchor) (n : Nat) :
    x.last n ≤ n ∧ (0 < x.last n → x.accepts (x.last n)) ∧
    ∀ c, c ≤ n → x.accepts c → c ≤ x.last n := by
  cases x with
  | free => exact ⟨Nat.le_refl _,fun _ => rfl,fun _ h _ => h⟩
  | blocked => exact ⟨Nat.zero_le _,fun h => by contradiction,fun _ _ h => by contradiction⟩
  | atLevel i =>
    obtain ⟨yes,le,high⟩ := greatest_spec i n
    refine ⟨le,fun pos => (decide_gap pos).mpr yes,?_⟩
    intro c bound ok
    by_cases small : c = 0
    · subst c;exact Nat.zero_le _
    exact high _ ((decide_gap (Nat.pos_of_ne_zero small)).mp ok) bound

theorem Test.bound {x : Test} {c : Nat} (yes : x.admit c) : c ≤ x.cap := by
  by_cases z : c = 0
  · subst c;exact Nat.zero_le _
  exact ((positive x (Nat.pos_of_ne_zero z)).mp yes).1

theorem Test.inner (x : Test) {c : Nat} (pos : 0 < c) (small : c < x.cap) :
    x.admit c = true ↔ x.interior.accepts c = true := by
  rw [positive _ pos,and_iff_right (Nat.le_of_lt small),atCut,ite_eq_right (Nat.ne_of_lt small)]

theorem Test.maximum (x : Test) :
    x.admit x.last ∧ ∀ c, x.admit c → c ≤ x.last := by
  rw [last]
  split
  next yes => exact ⟨yes,fun _ => bound⟩
  next no =>
    obtain ⟨low,valid,maximal⟩ := x.interior.maximum (x.cap-1)
    constructor
    · by_cases zero : x.interior.last (x.cap-1) = 0
      · rw [zero];rfl
      have pos := Nat.pos_of_ne_zero zero
      exact (inner x pos (by omega)).mpr (valid pos)
    · intro c ok
      by_cases zero : c = 0
      · subst c; exact Nat.zero_le _
      have le := bound ok
      have lt : c < x.cap := Nat.lt_of_le_of_ne le (fun eq => no (eq ▸ ok))
      exact maximal c (by omega) ((inner x (Nat.pos_of_ne_zero zero) lt).mp ok)

def optimalCut (d : Nat) (xs : List Client) := (gather d xs).last

theorem optimal {d : Nat} {xs : List Client} (ok : Valid d xs) :
    Supports d (optimalCut d xs) xs ∧ ∀ c, Supports d c xs → c ≤ optimalCut d xs := by
  rw [optimalCut,fold]
  exact ⟨(characterization ok).mp (Test.maximum _).1,
    fun _ yes => (Test.maximum _).2 _ ((characterization ok).mpr yes)⟩

theorem mixed {d : Nat} {xs : List Client} (ok : Valid d xs)
    (hit : (reduce d xs).interior = .blocked) (c : Nat) :
    Supports d c xs ↔ c = 0 ∨ (c = (reduce d xs).cap ∧ (reduce d xs).edge.accepts c) := by
  rw [← characterization ok]
  by_cases zero : c = 0
  · simp [zero,Test.admit]
  rw [Test.positive _ (Nat.pos_of_ne_zero zero),Test.atCut,hit]
  split <;> simp_all [Anchor.accepts]

theorem member {d c : Nat} {xs : List Client} (pos : 0 < c)
    (all : (reduce d xs).interior.accepts c) {x : Client} (mem : x ∈ xs) :
    (x.test d).interior.accepts c := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    have matchBoth := (Anchor.intersection pos (y.test d).interior (reduce d ys).interior).mp all
    rcases List.mem_cons.mp mem with rfl|inTail
    · exact matchBoth.1
    · exact ih matchBoth.2 inTail

theorem conflicting {x y : Client} {xs : List Client} (d : Nat)
    (left : x ∈ xs) (right : y ∈ xs) (wx : ¬ x.noWords) (wy : ¬ y.noWords)
    (different : x.initial ≠ y.initial) : (reduce d xs).interior = .blocked := by
  apply Anchor.ext
  intro c pos
  have gap (z : Client) (word : ¬ z.noWords) (yes : (z.test d).interior.accepts c) :
      Gap z.initial c := by
    rw [Client.test,ite_eq_right word] at yes
    split at yes
    · exact (decide_gap pos).mp yes
    · contradiction
  constructor
  · intro both
    have a := gap x wx (member pos both left)
    have b := gap y wy (member pos both right)
    exact False.elim (different (disjoint pos a b))
  · intro h;contradiction

theorem Test.normalize (x : Test) (c : Nat) :
    (Test.mk x.last x.interior .free).admit c = x.admit c := by
  by_cases zero : c = 0
  · subst c;rfl
  have pos := Nat.pos_of_ne_zero zero
  apply Bool.eq_iff_iff.mpr
  by_cases eq : c = x.last
  · subst c
    simp [Test.positive _ pos,Test.atCut,Anchor.accepts,x.maximum.1]
  have le := Test.bound x.maximum.1
  by_cases below : c < x.last
  · rw [Test.inner _ pos below,Test.inner _ pos (Nat.lt_of_lt_of_le below le)]
  · exact iff_of_false (fun h => by have : c ≤ x.last := Test.bound h;omega)
      (fun h => by have := x.maximum.2 _ h;omega)

end RCompress.Brotli.Common
