import RCompress.Formats.Zstd.Templates.Schedule.BestInstall

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def update (f : Profile) (j : Job) (n : Nat) : Profile :=
  ⟨choose f j n (active j),fun a =>
    if a ∈ active j then extend f j n a else f.slot a⟩

variable {f : Profile} {js : List Job} {a : Origin} {j : Job} {n : Nat}

theorem values (f : Profile) (j : Job) (n : Nat) (a : Origin) :
    ((update f j n).best (some a)).saved =
    max (update f j n).common.saved
      ((f.best (some a)).saved + if a ∈ active j then extra j else 0) := by
  have old := enough f j n (active j)
  rw [Profile.best,selected,update]
  simp only
  split
  · rfl
  · rw [Profile.best,selected]
    omega

theorem keepPrice (f : Profile) (j : Job) (n : Nat) (s : State) :
    (f.best s).saved ≤ ((update f j n).best s).saved := by
  cases s with
  | none => exact enough ..
  | some a => rw [values];omega

theorem winners (h : Exact f js) (j : Job) :
    (∀ s, (update f j js.length).common.sound s (j::js)) ∧
    ∀ a, ((update f j js.length).slot a).sound (some a) (j::js) := by
  refine ⟨fun s => feasible h s (fun _ e => e),?_⟩
  intro a
  simp only [update]
  split
  next on => exact extend_ok h on
  next => exact hold (h.slot _) _

end RCompress.Zstd.Templates.Schedule
