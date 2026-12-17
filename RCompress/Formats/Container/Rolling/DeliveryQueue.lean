import RCompress.Algorithms.Reservation.CompactFeed

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- Only overdue bytes already outside the decoder ring need a queue.
    The rear list is in reverse chronological order. -/
structure Pending where
  front : Bytes := []
  rear : Bytes := []
  deriving Repr, DecidableEq

namespace Pending

def view (q : Pending) := q.front ++ q.rear.reverse

def put (q : Pending) (xs : Bytes) : Pending :=
  if q.front.isEmpty && q.rear.isEmpty then ⟨xs,[]⟩
  else ⟨q.front,xs.reverseAux q.rear⟩

def pop (q : Pending) (n : Nat) : Bytes × Pending :=
  let first := q.front.take n
  if first.length = n then (first,⟨q.front.drop n,q.rear⟩)
  else
    let more := q.rear.reverse
    let k := n-first.length
    (first ++ more.take k,⟨more.drop k,[]⟩)

theorem put_view (q : Pending) (xs : Bytes) : (q.put xs).view = q.view ++ xs := by
  rw [put]
  split
  next empty =>
    simp only [Bool.and_eq_true,List.isEmpty_iff] at empty
    simp [view,empty.1,empty.2]
  next => simp [view,List.reverseAux_eq,List.append_assoc]

theorem pop_view (q : Pending) (n : Nat) :
    (q.pop n).1 = q.view.take n ∧ (q.pop n).2.view = q.view.drop n := by
  simp only [pop,view,List.length_take]
  split
  next short =>
    have enough : n ≤ q.front.length := by omega
    rw [List.take_append_of_le_length enough,List.drop_append_of_le_length enough]
    exact ⟨rfl,rfl⟩
  next long =>
    have small : q.front.length ≤ n := by omega
    simp [List.take_append,List.drop_append,Nat.min_eq_right small,List.drop_eq_nil_of_le small]

/-- Charge each byte moved out of reversed storage once. No queue
    length calculation is required on the executable path. -/
def turns (q : Pending) (n : Nat) := if n ≤ q.front.length then 0 else q.rear.length

theorem balance (q : Pending) (xs : Bytes) (n : Nat) :
    let added := q.put xs
    added.turns n + (added.pop n).2.rear.length ≤ q.rear.length+xs.length := by
  have move (a : Pending) :
      a.turns n + (a.pop n).2.rear.length = a.rear.length := by
    simp only [turns,pop,List.length_take]
    split <;> split <;> simp <;> omega
  intro added
  rw [move]
  unfold added put
  split <;> simp [List.reverseAux_eq,Nat.add_comm]

end Pending

end RCompress.Container.Rolling
