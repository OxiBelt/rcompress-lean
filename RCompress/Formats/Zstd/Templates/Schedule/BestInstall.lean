import RCompress.Formats.Zstd.Templates.Schedule.NewTree

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def choose (f : Profile) (j : Job) (n : Nat) (candidates : List Origin) :=
  candidates.foldr (fun a current => prefer current (buy f j n a)) f.common

variable {f : Profile} {j : Job} {js : List Job} {a : Origin} {xs : List Origin}

theorem enough (f : Profile) (j : Job) (n : Nat) (xs : List Origin) :
    f.common.saved ≤ (choose f j n xs).saved := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change _ ≤ (prefer (choose f j n xs) (buy f j n x)).saved
    rw [selected]
    omega

theorem maximum (mem : a ∈ xs) (f : Profile) (j : Job) (n : Nat) :
    (buy f j n a).saved ≤ (choose f j n xs).saved := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change _ ≤ (prefer (choose f j n xs) (buy f j n x)).saved
    rw [selected]
    rcases List.mem_cons.mp mem with rfl|hit
    · exact Nat.le_max_right ..
    · exact Nat.le_trans (ih hit) (Nat.le_max_left ..)

theorem affordable (on : a ∈ active j) (f : Profile) (n : Nat) :
    (extend f j n a).saved ≤ (choose f j n (active j)).saved + Reduction.bound a := by
  have h := maximum on f j n
  have c : charge none a = Reduction.bound a := by simp [charge]
  simp only [buy,c] at h
  split at h <;> first | omega | (simp only at h;omega)

theorem feasible (h : Exact f js) (s : State) (all : xs ⊆ active j) :
    (choose f j js.length xs).sound s (j::js) := by
  induction xs with
  | nil => exact hold (h.common _) _
  | cons x xs ih =>
    exact selectSound (ih (fun _ mem => all (List.mem_cons_of_mem _ mem)))
      (buy_ok h (all List.mem_cons_self) _)

end RCompress.Zstd.Templates.Schedule
