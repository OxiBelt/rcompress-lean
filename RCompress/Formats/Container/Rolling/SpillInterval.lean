import RCompress.Formats.Container.Rolling.OutputInterval

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

def request (sent n first last : Nat) := (max sent first,max last (sent+n))

def Pending.issue (q : Pending) (incoming : Bytes) (n : Nat) :=
  (q.put incoming).pop n

theorem issue (xs : Bytes) {sent first last : Nat} (order : first ≤ last)
    {q : Pending} (old : q.view = portion xs sent first) (n : Nat) :
    let r := request sent n first last
    let fresh := q.issue (portion xs r.1 r.2) n
    fresh.1 = portion xs sent (sent+n) ∧
      fresh.2.view = portion xs (sent+n) last := by
  have split := Pending.pop_view (q.put (portion xs (max sent first) (max last (sent+n)))) n
  rw [Pending.put_view,old,joined xs (Nat.le_trans order (Nat.le_max_left ..)),
    (cut xs sent n last).1,(cut xs sent n last).2] at split
  exact split

theorem conserve (q : Pending) (incoming : Bytes) (n : Nat) :
    let fresh := q.issue incoming n
    q.view.length+incoming.length = fresh.1.length+fresh.2.view.length ∧
      fresh.1.length ≤ n := by
  obtain ⟨a,b⟩ := (q.put incoming).pop_view n
  dsimp only [Pending.issue]
  rw [a,b,Pending.put_view,List.length_take,List.length_drop,List.length_append]
  omega

/-- At a live boundary the ring and overflow list cover disjoint
    intervals. Their total length is the larger of the two demands. -/
theorem union (xs : Bytes) (sent used : Nat) (fit : used ≤ xs.length) :
    (portion xs sent (xs.length-used)).length + used =
      max used (xs.length-sent) := by
  rw [length];omega

end RCompress.Container.Rolling
