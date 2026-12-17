import RCompress.Algorithms.Reservation.ScheduledSeries

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

variable {p : Limits} {a b : History} {h out : Bytes} {plan : List Nat}
    {parts : List (List Token)} {k left : Nat}

theorem preserved (ok : Holds a p.window plan h)
    (hit : sequence p a k parts = .ok (out,b,left)) :
    Holds b p.window plan (h++out) := by
  induction parts generalizing a h k out with
  | nil =>
    rw [sequence] at hit
    cases hit
    simpa using ok
  | cons ts rest ih =>
    rw [sequence] at hit
    split at hit
    next => contradiction
    next data mid credit run =>
      split at hit
      next => contradiction
      next ys c remaining finish =>
        cases hit
        have first := (continues ok run).1
        rw [← List.append_assoc]
        exact ih first finish

theorem exact (ok : Holds a p.window plan h) :
    (∃ b left, sequence p a k parts = .ok (out,b,left)) ↔
      Expands p h parts.flatten out ∧ out.length ≤ k := by
  have eq := seriesEq ok k parts
  constructor
  · rintro ⟨state,last,done⟩
    rw [done,observe] at eq
    have valid := feed_iff.mp eq.symm
    exact ⟨valid.1,valid.2.1⟩
  · rintro ⟨legal,room⟩
    rw [feed_iff.mpr ⟨legal,room,rfl⟩] at eq
    cases hit : sequence p a k parts with
    | error => rw [hit,observe] at eq;contradiction
    | ok pair =>
      obtain ⟨ys,s,c⟩ := pair
      rw [hit,observe] at eq
      have same := congrArg Prod.fst (Except.ok.inj eq)
      change ys = out at same
      subst ys
      exact ⟨_,_,rfl⟩

theorem roundTrip (ok : Holds a p.window plan h) (code : Expands p h parts.flatten out)
    (paid : out.length ≤ k) :
    ∃ b, sequence p a k parts = .ok (out,b,k-out.length) ∧
      Same b (Buffer.load a out) ∧ Holds b p.window plan (h++out) := by
  obtain ⟨state,left,hit⟩ := (exact ok).mpr ⟨code,paid⟩
  have agreed := seriesEq ok k parts
  rw [hit,observe] at agreed
  have last := (feed_iff.mp agreed.symm).2.2
  have eq : left = k-out.length := congrArg LZ.State.left last
  have good := preserved ok hit
  exact ⟨state,by rwa [← eq],congruent good (ok.load _),good⟩

end Batch

end Buffer

end RCompress.LZ.Reservation
