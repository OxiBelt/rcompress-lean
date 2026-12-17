import RCompress.Formats.Brotli.Snapshots.Order.PrunedOrders

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Family

variable {n u : Nat} {f : Family} {g : Search}

theorem limits (f : Family) (n u : Nat) (g : Search) :
    let log := ((f.schedule n u).run g).trace
    1 ≤ log.length ∧ log.length ≤ 3 ∧ log = [Aim.sum,.body,.two].take log.length := by
  rw [exactTrace]
  split
  · split <;> simp
  · simp

theorem completePage (aligned : f.terminal.length = 8*u) (n : Nat) (g : Search) :
    ((f.schedule n u).run g).trace = [.sum] := by
  rw [exactTrace]
  split
  next yes => exact (Nat.not_lt_of_ge (Nat.le_of_eq aligned.symm) yes.1).elim
  next => rfl

theorem rare (v : f.Valid n) (ok : f.Good n g)
    (three : ((f.schedule n u).run g).trace.length = 3) :
    8 < n ∧ 8 < f.pages ∧ f.terminal.length < 8*u ∧
      ∃ k, (f.point (g .body)).total = 2^k := by
  rw [exactTrace] at three
  split at three
  next more =>
    split at three
    next gap =>
      have h := Point.restriction gap
      have r := high v (ok.perm .body)
      have eq := gap.1.2.1
      have w : 3 < bits n := by omega
      exact ⟨power.mp w,h.1,more.1,⟨_,h.2⟩⟩
    next => simp at three
  next => simp at three

/-- Sum work across searches, allowing the same optimizer memory to be reused. -/
def visits (n : Nat) (r : Result) := r.trace.length*2^n
def choices (n : Nat) (r : Result) := r.trace.length*moves n

theorem costs (f : Family) (n u : Nat) (g : Search) :
    let a := (f.schedule n u).run g
    visits n a ≤ 3*2^n ∧ choices n a ≤ 3*(n*2^n/2) := by
  have bound := (limits f n u g).2.1
  exact ⟨Nat.mul_le_mul_right _ bound,by
    simp only [choices,OrderDP.exact];exact Nat.mul_le_mul_right _ bound⟩

theorem peak (f : Family) (u : Nat) (g : Search) :
    let a := (f.schedule 16 u).run g
    visits 16 a ≤ 196608 ∧ choices 16 a ≤ 1572864 := costs ..

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
