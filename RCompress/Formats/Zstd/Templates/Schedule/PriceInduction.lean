import RCompress.Formats.Zstd.Templates.Schedule.SavingsLimit

namespace RCompress.Zstd.Templates.Schedule
open Huffman

theorem inductionStep {f : Profile} {js : List Job} (h : Exact f js) (j : Job) :
    Exact (update f j js.length) (j::js) := by
  obtain ⟨common,slots⟩ := winners h j
  refine ⟨common,slots,?_⟩
  intro state log n path
  have base : baseline (j::js) = j.plain + baseline js := rfl
  rw [base]
  cases path with
  | keep prior =>
    have before := h.lower _ _ _ prior
    have after := keepPrice f j js.length state
    omega
  | use hit prior =>
    have before := h.lower _ _ _ prior
    have after := action (s := state) h hit js.length
    omega

def empty : Profile := ⟨{},fun _ => {}⟩

theorem initial : Exact empty [] := by
  refine ⟨fun _ => ⟨0,.nil _,Nat.le_refl _⟩,fun _ => ⟨0,.nil _,Nat.le_refl _⟩,?_⟩
  intro state marks cost path
  exact Nat.zero_le _

def solve : List Job → Profile
  | [] => empty
  | j::js => update (solve js) j js.length

theorem exactSolve (js : List Job) : Exact (solve js) js := by
  induction js with
  | nil => exact initial
  | cons j js ih => exact inductionStep ih j

end RCompress.Zstd.Templates.Schedule
