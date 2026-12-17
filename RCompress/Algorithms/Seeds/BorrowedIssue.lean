import RCompress.Algorithms.Seeds.ReachEngine

namespace RCompress.LZ.Seed

variable {s : Tape} {prior h : Bytes} {p : Limits} {e : Tape.Engine}

theorem issueEq (ok : s.Staged p.window prior h) (cap : Capable e) (t : Token) :
    Tape.issue e p s t = (step? p h t).map s.append := by
  cases t with
  | lit b => simp [Tape.issue,step?,Tape.append_cons]
  | copy d n =>
    rw [Tape.issue,step?]
    by_cases range : Range p d n
    · have equiv := guardEq ok range.1
      by_cases pos : 0 < d
      · by_cases fits : d ≤ s.available
        · rw [ite_eq_left ⟨range,pos,fits⟩,ite_eq_left ⟨range,pos,equiv.mp fits⟩,
            cap ok pos range.1 fits];rfl
        · simp [fits,mt equiv.mpr fits]
      · simp [pos]
    · simp [range]

theorem issueResult {u : Tape} {t : Token} (ok : s.Staged p.window prior h) (cap : Capable e) :
    Tape.issue e p s t = some u ↔ ∃ x, Step p h t x ∧ u = s.append x := by
  rw [issueEq ok cap,Option.map_eq_some_iff]
  simp only [step_iff,eq_comm (a := u)]

end RCompress.LZ.Seed
