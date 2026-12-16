import RCompress.Formats.Deflate.Learned.LearnedSkipping
import RCompress.Algorithms.Waves.JumpPolicy

namespace RCompress.Deflate.Learned.Reach
open LZ Wave Wave.Joint Wave.Local.Skip

variable {b : Model} {k : Quote.Layout} {r : Request} {d : Nat} {q : State}

def Plan.gap (p : Plan) (policy : Policy p.support) (d : Nat) (q : State) :=
  if d = 0 then 0 else policy.choose q.marks (p.request.source.length+1-d)

theorem Plan.safe (p : Plan) (s : Policy p.support) (d : Nat) (q : State) :
    Safe p.support q.marks (p.request.source.length+1-d) (p.gap s d q) := by
  rw [gap]
  split
  · exact safe_zero ..
  · exact s.sound ..

theorem Tracks.after (h : Tracks b k r d q) (s : Policy (mask b r.work.cap)) :
    let j := (plan b k r).gap s d q
    Tracks b k r (d+j) (q.blank j) := by
  have safe := (plan b k r).safe s d q
  by_cases endAt : d = 0
  · simp only [Plan.gap,endAt,ite_true,Nat.add_zero]
    rw [q.nil (by rw [h.size];exact h.space)]
    rwa [endAt] at h
  · have leap : (plan b k r).gap s d q ≤ r.source.length+1-d := safe.1
    have pos : 0 < d := Nat.pos_of_ne_zero endAt
    by_cases left : d ≤ r.source.length+1
    · exact h.skip pos (by omega) safe.2
    · have eq : (plan b k r).gap s d q = 0 := by omega
      simp only [eq,Nat.add_zero]
      rw [q.nil (by rw [h.size];exact h.space)]
      exact h

theorem Tracks.done (h : Tracks b k r d q) (s : Policy (mask b r.work.cap))
    (valid : d ≤ r.source.length) (enough : r.source.length < d+(plan b k r).gap s d q) :
    trace r (Quote.reader b k) (r.source.length+1) = [] := by
  have pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro fail
    have empty : (plan b k r).gap s d q = 0 := by simp [Plan.gap,show d = 0 by omega]
    omega
  let j := r.source.length-d
  have lt : j < (plan b k r).gap s d q := by omega
  have ok := (plan b k r).safe s d q
  have cache := h.skip pos (j := j) (by omega) (Wave.Local.Skip.shorter ok.2 (by omega))
  have eq := cache.row (by omega)
  have none : mask b r.work.cap &&& (q.blank j).marks = 0 := q.cleared ok.2 lt
  rw [disjoint (by omega) (by omega) none,show d+j = r.source.length by omega] at eq
  exact eq.symm

end RCompress.Deflate.Learned.Reach
