import RCompress.Algorithms.Reservation.ScheduledOutcome

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

def sequence (p : Limits) (a : History) (credit : Nat) :
    List (List Token) → Output
  | [] => .ok ([],a,credit)
  | ts::rest =>
    match decode p a credit ts with
    | .error e => .error e
    | .ok (xs,b,left) =>
      match sequence p b left rest with
      | .error e => .error e
      | .ok (ys,c,last) => .ok (xs++ys,c,last)

variable {p : Limits} {a : History} {h : Bytes} {plan : List Nat}

theorem seriesEq (ok : Holds a p.window plan h) (credit : Nat) (packets : List (List Token)) :
    observe (sequence p a credit packets) =
      feed p (LZ.start p h credit) packets.flatten := by
  induction packets generalizing a h credit with
  | nil =>
    rw [sequence,observe,List.flatten_nil,feed,ok.retained]
    rfl
  | cons ts rest ih =>
    rw [List.flatten_cons,feed_append,← observed ok,sequence]
    cases out : decode p a credit ts with
    | error => rfl
    | ok pair =>
      obtain ⟨xs,b,left⟩ := pair
      have live := (continues ok out).1
      have tail := ih live left
      have eq : LZ.start p (h++xs) left = ⟨b.ring.retained,left⟩ := by rw [live.retained];rfl
      rw [eq] at tail
      dsimp only [observe,LZ.chain]
      rw [← tail]
      cases sequence p b left rest with
      | error => rfl
      | ok pair =>
        obtain ⟨ys,c,last⟩ := pair
        rfl

theorem fault {e : Fault} {credit : Nat} {packets : List (List Token)}
    (ok : Holds a p.window plan h) :
    sequence p a credit packets = .error e ↔ feed p (LZ.start p h credit) packets.flatten = .error e := by
  rw [← seriesEq ok]
  cases sequence p a credit packets with
  | error => simp [observe]
  | ok pair => obtain ⟨xs,b,left⟩ := pair;simp [observe]

end Batch

end Buffer

end RCompress.LZ.Reservation
