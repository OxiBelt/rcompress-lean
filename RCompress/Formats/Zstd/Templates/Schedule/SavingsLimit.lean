import RCompress.Formats.Zstd.Templates.Schedule.ForwardWitness

namespace RCompress.Zstd.Templates.Schedule
open Huffman

variable {js : List Job} {j : Job} {s : State} {a : Origin} {f : Profile}

/-- No action is needed on a row that cannot save even a reuse byte. -/
theorem inactive (h : Exact f js) (seen : a ∈ j.allowed) (no : a ∉ active j) (n : Nat) :
    j.plain+(f.best (some a)).saved ≤
      j.reuse+charge s a+((update f j n).best s).saved := by
  have fee : j.plain ≤ j.reuse := by
    apply Nat.le_of_not_gt
    intro cheap
    exact no (active_iff.mpr ⟨cheap,seen⟩)
  by_cases eq : s = some a
  · subst s
    have := keepPrice f j n (some a)
    omega
  · rw [charge,ite_eq_right eq]
    have prior := range h (some a)
    rw [credit] at prior
    have next := keepPrice f j n s
    have := fallback f s
    omega

theorem action (h : Exact f js) (seen : a ∈ j.allowed) (n : Nat) :
    j.plain+(f.best (some a)).saved ≤
      j.reuse+charge s a+((update f j n).best s).saved := by
  by_cases activeNow : a ∈ active j
  · by_cases eq : s = some a
    · subst s
      rw [values,ite_eq_left activeNow]
      unfold extra
      omega
    · rw [charge,ite_eq_right eq]
      have le := affordable activeNow f n
      have comp := fallback (update f j n) s
      change (f.best (some a)).saved+(j.plain-j.reuse) ≤
        (update f j n).common.saved + Reduction.bound a at le
      omega
  · exact inactive h seen activeNow n

end RCompress.Zstd.Templates.Schedule
