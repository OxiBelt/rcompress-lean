import RCompress.Algorithms.Waves.SetupPareto

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

theorem available (lo hi : Nat) (js : List Job) : solve lo hi js ≠ [] := by
  obtain ⟨fs,ok⟩ : ∃ fs, Real js lo hi fs :=
    ⟨⟨loss js lo (adapt js lo),loss js hi (adapt js lo),adapt js lo⟩,(optimal js lo).1,rfl,rfl⟩
  obtain ⟨x,hit,_⟩ := (frontier lo hi js).covers fs ok
  intro no
  rw [no] at hit;contradiction

def robust (lo hi : Nat) (js : List Job) :=
  (solve lo hi js).minOn Mix.peak (available lo hi js)

def Guarantees (js : List Job) (lo hi : Nat) (flags : List Bool) (b : Nat) :=
  flags.length = js.length ∧ ∀ rate, lo ≤ rate → rate ≤ hi → loss js rate flags ≤ b

variable {lo hi b : Nat} {js : List Job} {flags : List Bool} {x : Mix}

theorem peak_iff (ok : Real js lo hi x) (le : lo ≤ hi) :
    Guarantees js lo hi x.flags b ↔ x.peak ≤ b := by
  have ⟨length,one,two⟩ := ok
  rw [Guarantees,and_iff_right length,Mix.peak,one,two,← exact length le]
  rfl

theorem chosen (lo hi : Nat) (js : List Job) :
    (robust lo hi js) ∈ solve lo hi js := List.minOn_mem

theorem realizes (le : lo ≤ hi) (js : List Job) :
    Guarantees js lo hi (robust lo hi js).flags (robust lo hi js).peak :=
  (peak_iff ((frontier lo hi js).valid _ (chosen ..)) le).mpr (Nat.le_refl _)

theorem minimax (le : lo ≤ hi) (ok : Guarantees js lo hi flags b) :
    (robust lo hi js).peak ≤ b := by
  let y : Mix := ⟨loss js lo flags,loss js hi flags,flags⟩
  have live : Real js lo hi y := ⟨ok.1,rfl,rfl⟩
  obtain ⟨z,mem,cheap⟩ := (frontier lo hi js).covers y live
  have small : (robust lo hi js).peak ≤ z.peak := List.apply_minOn_le_of_mem mem
  exact Nat.le_trans small (Nat.le_trans (show z.peak ≤ y.peak from
    Nat.max_le.mpr ⟨Nat.le_trans cheap.1 (Nat.le_max_left ..),Nat.le_trans cheap.2 (Nat.le_max_right ..)⟩)
    ((peak_iff live le).mp ok))

theorem meets (le : lo ≤ hi) :
    (∃ fs, Guarantees js lo hi fs b) ↔ (robust lo hi js).peak ≤ b := by
  constructor
  · rintro ⟨fs,ok⟩;exact minimax le ok
  · intro cap
    exact ⟨_,(peak_iff ((frontier lo hi js).valid _ (chosen ..)) le).mpr cap⟩

end RCompress.LZ.Wave.Shortcut.Bands.Setup

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

variable {lo hi : Nat} {js : List Job} {x y : Mix}

theorem across (one : Real js lo hi x) (two : Real js lo hi y) (le : lo ≤ hi) :
    order.le x y ↔
      ∀ rate, lo ≤ rate → rate ≤ hi → cost js rate x.flags ≤ cost js rate y.flags := by
  have point (price : Nat) (u v : Mix) (a : u.flags.length = js.length)
      (b : v.flags.length = js.length) : loss js price u.flags ≤ loss js price v.flags ↔
        cost js price u.flags ≤ cost js price v.flags := by
    have l := cheapest a price
    have h := cheapest b price
    unfold loss;omega
  change x.first ≤ y.first ∧ x.last ≤ y.last ↔ _
  rw [one.2.1,one.2.2,two.2.1,two.2.2,point lo x y one.1 two.1,point hi x y one.1 two.1]
  constructor
  · rintro ⟨left,right⟩ rate l h
    by_cases small : slope js x.flags ≤ slope js y.flags
    · have a := affine js x.flags lo (rate-lo)
      have b := affine js y.flags lo (rate-lo)
      rw [Nat.add_sub_cancel' l] at a b
      exact Nat.le_trans (Nat.le_of_eq a) (Nat.le_trans (Nat.add_le_add left (Nat.mul_le_mul_right _ small))
        (Nat.le_of_eq b.symm))
    · have a := affine js x.flags rate (hi-rate)
      have b := affine js y.flags rate (hi-rate)
      rw [Nat.add_sub_cancel' h] at a b
      have := Nat.mul_le_mul_right (hi-rate) (Nat.le_of_not_ge small)
      omega
  · exact fun h => ⟨h _ (Nat.le_refl _) le,h _ le (Nat.le_refl _)⟩

theorem example_pair : (robust 1 5 [⟨3,1⟩,⟨3,1⟩]).peak = 2 := by decide +kernel

end RCompress.LZ.Wave.Shortcut.Bands.Setup
