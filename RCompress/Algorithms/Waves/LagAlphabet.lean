import RCompress.Algorithms.Waves.RelativeIndex
import RCompress.Core.Numbering

namespace RCompress.LZ.Wave.Local.Code

/-- The oldest half of a jump is observed only after adding an
    age of at least 2^j. Values at or above W-2^j are equivalent. -/
def bound (w j : Nat) := w-(2^j+2^j)
def index (w j x : Nat) := min (bound w j) (x-2^j)
def bits (w j : Nat) :=
  let high := bound w j
  if high = 0 then 0 else high.log2+1

def Input (w j x : Nat) := min w (2^j) ≤ x ∧ x ≤ w

def Same (w j x y : Nat) := ∀ d, uses w j d → min w (d+x) = min w (d+y)

variable {w j x y : Nat}

theorem observe (ok : Input w j x) (d : Nat) (use : uses w j d) :
    min w (d+(2^j+index w j x)) = min w (d+x) := by
  have := (useful ..).mp use
  unfold Input at ok
  unfold index bound
  omega

theorem equivalent (a : Input w j x) (b : Input w j y) :
    Same w j x y ↔ index w j x = index w j y := by
  constructor
  · intro all
    by_cases h : 2^j + 2^j < w
    · have first := all (2^j) ((useful ..).mpr ⟨Nat.le_refl _,h⟩)
      unfold Input at a b
      unfold index bound;omega
    · unfold index bound;omega
  · intro h d allowed
    rw [← observe a d allowed,← observe b d allowed,h]

theorem representative {i : Nat} (ok : i ≤ bound w j) :
    Input w j (min w (2^j)+i) ∧ index w j (min w (2^j)+i) = i := by
  have pos : 0 < 2^j := Nat.pow_pos (by decide)
  unfold bound at ok
  unfold Input index bound
  omega

/-- A closed cell codec covers every admissible numerical age query
    independently of other columns and the execution that produced it. -/
def Possible (w j : Nat) (α : Type) :=
  ∃ (put : Nat → α) (answer : α → Nat → Nat),
    ∀ x, Input w j x → ∀ d, uses w j d → answer (put x) d = min w (d+x)

theorem exact {α : Type} (q : Numbering α) : Possible w j α ↔ bound w j < q.count := by
  constructor
  · rintro ⟨put,get,restore⟩
    let pool := Numbering.numbers (bound w j+1) (Nat.succ_pos _)
    let sample := fun i : Fin (bound w j+1) => min w (2^j)+i.val
    have full (i : Fin (bound w j+1)) : Input w j (sample i) ∧ index w j (sample i) = i.val :=
      representative (Nat.le_of_lt_succ i.isLt)
    refine pool.minimum (fun i => q.rank (put (sample i))) ?_ q.count (fun _ => q.bound _)
    intro a b same
    have hits := congrArg q.unrank same
    rw [q.decode,q.decode] at hits
    have law : Same w j (sample a) (sample b) := by
      intro d use
      rw [← restore _ (full a).1 d use,← restore _ (full b).1 d use,hits]
    have e := (equivalent (full a).1 (full b).1).mp law
    exact Fin.ext ((full a).2.symm.trans (e.trans (full b).2))
  · intro fits
    refine ⟨fun x => q.unrank (index w j x),
      fun value d => min w (d+(2^j+q.rank value)),?_⟩
    intro x ok d use
    have bound : index w j x < q.count :=
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) fits
    dsimp only
    rw [q.encode _ bound,observe ok d use]

end RCompress.LZ.Wave.Local.Code

namespace RCompress.LZ.Wave.Local.Code

theorem width_iff (w j b : Nat) : bits w j ≤ b ↔ bound w j < 2^b := by
  rw [bits]
  by_cases z : bound w j = 0
  · simp [z,Nat.pow_pos]
  · simp only [z,↓reduceIte]
    exact Nat.log2_lt z

theorem minimum (w j b : Nat) : Possible w j (BitVec b) ↔ bits w j ≤ b := by
  rw [exact (Numbering.word _),width_iff];rfl

abbrev Word (w j : Nat) := BitVec (bits w j)
def save (w j x : Nat) : Word w j := BitVec.ofNat _ (index w j x)
def load {w j : Nat} (q : Word w j) := 2^j + q.toNat

theorem kept (w j x : Nat) : (save w j x).toNat = index w j x := by
  have pos : index w j x < 2^bits w j :=
    Nat.lt_of_le_of_lt (Nat.min_le_left ..) ((width_iff w j _).mp (Nat.le_refl _))
  rw [save,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pos]

theorem readback {w j x d : Nat} (ok : Input w j x) (need : uses w j d) :
    min w (d+load (save w j x)) = min w (d+x) := by
  rw [load,kept,observe ok _ need]

def checked {w j : Nat} (q : Word w j) := decide (q.toNat ≤ bound w j)

theorem admits {w j : Nat} (q : Word w j) :
    checked q ↔ ∃ x, Input w j x ∧ save w j x = q := by
  rw [checked,decide_eq_true_eq]
  constructor
  · intro fit
    have h := representative fit
    refine ⟨_,h.1,BitVec.eq_of_toNat_eq ?_⟩
    rw [kept,h.2]
  · rintro ⟨x,_,rfl⟩
    rw [kept];exact Nat.min_le_left ..

end RCompress.LZ.Wave.Local.Code
