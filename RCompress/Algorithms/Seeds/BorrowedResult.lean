import RCompress.Algorithms.Seeds.BorrowedRun

namespace RCompress.LZ.Seed

variable {s u : Tape} {prior h : Bytes} {p : Limits} {e : Tape.Engine}
  {ts : List Token} {k left : Nat}

theorem exactRun (ok : s.Staged p.window prior h) (cap : Capable e) :
    Tape.run e p s k ts = .ok (u,left) ↔
    ∃ x, Expands p h ts x ∧ x.length ≤ k ∧ u = s.append x ∧ left = k-x.length := by
  rw [result ok cap]
  constructor
  · intro success
    cases hit : feed p (start p h k) ts with
    | error => simp [hit,Tape.project] at success
    | ok state =>
      obtain ⟨x,last⟩ := state
      obtain ⟨valid,le,rfl⟩ := feed_iff.mp hit
      rw [hit,Tape.project] at success
      cases success
      exact ⟨_,valid,le,rfl,rfl⟩
  · rintro ⟨x,valid,le,rfl,rfl⟩
    rw [feed_iff.mpr ⟨valid,le,rfl⟩];rfl

theorem occupancy (ok : s.Staged p.window prior h) (cap : Capable e)
    (success : Tape.run e p s k ts = .ok (u,left)) :
    u.base = s.base ∧ u.out.size + left = s.out.size + k ∧
    u.base.cells.size + u.out.size ≤ min p.window prior.length + s.out.size +
      min k (ts.length * max 1 p.maxLength) ∧
    u.Staged p.window prior (prior ++ u.out.toList) := by
  obtain ⟨x,valid,le,rfl,rfl⟩ := (exactRun ok cap).mp success
  have size := valid.bound
  have bytes := ok.size.1
  refine ⟨rfl,by rw [Tape.out_size];omega,?_,ok.1,rfl⟩
  rw [Tape.out_size]
  change s.base.cells.size + _ ≤ _
  omega

end RCompress.LZ.Seed
