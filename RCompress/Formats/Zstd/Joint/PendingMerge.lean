import RCompress.Formats.Zstd.Joint.PendingHybrid

namespace RCompress.Zstd.Joined.Pending.Merge
open Bands

def after (lo : Nat) : List Nat → List Nat
  | [] => []
  | a::as => if lo < a then a :: after a as else after lo as

variable {lo p i : Nat} {xs : List Nat} {x y : Late}

theorem represents (ok : xs.Pairwise (· ≤ ·)) :
    p ∈ after lo xs ↔ p ∈ xs ∧ lo < p := by
  induction xs generalizing lo with
  | nil => simp [after]
  | cons a as ih =>
    obtain ⟨least,tail⟩ := List.pairwise_cons.mp ok
    rw [after,List.mem_cons]
    split
    · rw [List.mem_cons,ih tail]
      by_cases eq : p = a
      · simp [eq];assumption
      by_cases mem : p ∈ as
      · have := least _ mem
        simp [eq,mem];omega
      simp [eq,mem]
    · rw [ih tail]
      by_cases eq : p = a
      · subst p;simp [*]
      simp [eq]

theorem strict (ok : xs.Pairwise (· ≤ ·)) : (after lo xs).Pairwise (· < ·) := by
  induction xs generalizing lo with
  | nil => exact .nil
  | cons a as ih =>
    have tail := (List.pairwise_cons.mp ok).2
    rw [after]
    split
    · exact List.pairwise_cons.mpr ⟨fun _ h => ((represents tail).mp h).2,ih tail⟩
    · exact ih tail

theorem small (xs : List Nat) (lo : Nat) : (after lo xs).length ≤ xs.length := by
  induction xs generalizing lo with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    rw [after,List.length_cons]
    split
    · exact Nat.succ_le_succ (ih a)
    · exact Nat.le_succ_of_le (ih lo)

theorem sorted (x : Late) : (cutSet x).Pairwise (· ≤ ·) := by
  cases x with
  | raw => exact .nil
  | pending l m n last =>
    rw [cutSet,cuts,List.pairwise_map]
    have ordered : Seq.litBands.Pairwise (fun a b => a.last ≤ b.last) := by decide +kernel
    exact ordered.imp (by intro a b h;omega)

def merged (x y : Late) := (cutSet x).merge (cutSet y) (fun a b => decide (a ≤ b))

theorem weak (x y : Late) : (merged x y).Pairwise (· ≤ ·) := by
  have h := List.pairwise_merge (le := fun a b : Nat => decide (a ≤ b))
    (by intro a b c; simp;omega) (by intro a b;simp;omega)
    (cutSet x) (cutSet y) (by simpa using sorted x) (by simpa using sorted y)
  simpa [merged] using h

def scan (i : Nat) (x y : Late) :=
  (0 :: after 0 (merged x y)).filter (fun p => decide (p ≤ i))

theorem order (i : Nat) (x y : Late) : (scan i x y).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_cons.mpr
    ⟨fun _ h => ((represents (weak x y)).mp h).2,strict (weak x y)⟩)

theorem mem : p ∈ scan i x y ↔ p ∈ points i x y := by
  simp only [scan,points,List.mem_filter,List.mem_cons,represents (weak x y),
    List.mem_append]
  rw [merged,List.mem_merge]
  by_cases z : p = 0
  · simp [z]
  · simp [z,Nat.pos_of_ne_zero z]

theorem cap (i : Nat) (x y : Late) : (scan i x y).length ≤ 73 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_cons]
  have h := small (merged x y) 0
  rw [merged,List.length_merge] at h
  have := size x
  have := size y
  unfold merged
  omega

end RCompress.Zstd.Joined.Pending.Merge
