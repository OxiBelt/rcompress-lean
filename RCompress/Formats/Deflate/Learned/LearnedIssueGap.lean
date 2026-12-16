import RCompress.Formats.Deflate.Learned.LearnedRoundedLoss

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

theorem lanes {w : Nat} {ops : List Op} {us : List Task}
    (live : Schedule [Direct.mode w] ops us) : ops.length ≤ us.length * w := by
  induction live with
  | nil => simp
  | @issue xs ys m tail allowed ok _ ih =>
    obtain rfl := List.mem_singleton.mp allowed
    have len : xs.length ≤ w := ok.2.1
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih len

variable {b : Model} {r : Request} {dom : Domain} {p q : Price}

theorem issue_bounds (one : BitPrice b r dom p) :
    p.2 ≤ r.source.length ∧ r.source.length ≤ p.2*r.width := by
  obtain ⟨_,_,_,spell,ops,prog,us,sched,cnt⟩ := one
  have eq := Wave.size (prog.read spell.legal.1)
  rw [← cnt,eq]
  exact ⟨sched.count.2,lanes sched⟩

theorem issue_gap (wide : 0 < r.width) (one : BitPrice b r dom p) (two : BitPrice b r dom q) :
    p.2-q.2 ≤ r.source.length-(r.source.length+r.width-1)/r.width := by
  have low := (issue_bounds two).2
  have small : (r.source.length+r.width-1)/r.width ≤ q.2 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul wide,Nat.succ_mul]
    omega
  have cap := (issue_bounds one).1
  omega

theorem max_short {k : Nat} (size : r.source.length ≤ k)
    (one : BitPrice b r dom p) (two : BitPrice b r dom q) : p.2-q.2 ≤ k-1 := by
  have hi := (issue_bounds one).1
  by_cases positive : 0 < q.2
  · omega
  · have empty := (issue_bounds two).2
    rw [show q.2 = 0 by omega,Nat.zero_mul] at empty
    omega

theorem realized_gap :
    ∃ p q, Project.Minimal (BitPrice Seeded.studyBook Seeded.request Seeded.request.work.domain) p ∧
      Project.Minimal (BitPrice Seeded.studyBook Seeded.request Seeded.request.work.domain) q ∧
      p.1 < q.1 ∧ (roundPrice p).1 = (roundPrice q).1 ∧ p.2-q.2 = 2 :=
  ⟨(131,3),(134,1),(Seeded.trade _).mpr (.inr rfl),
    (Seeded.trade _).mpr (.inl rfl),by decide,rfl,rfl⟩

end RCompress.Deflate.Learned
