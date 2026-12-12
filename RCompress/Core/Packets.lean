import RCompress.Spec.LZ

namespace RCompress.Packets

structure Cursor (α : Type) where
  state : α
  tail : Bytes
  deriving Repr, BEq

variable {α : Type} (size : Nat) (step : α → Bytes → α)

/-- Consume complete packets from the left. The final fragment has
    strictly fewer than size bytes. -/
inductive Groups : α → Bytes → Cursor α → Prop where
  | done {s rest} : rest.length < size → Groups s rest ⟨s,rest⟩
  | take {s packet rest finalState} : packet.length = size →
      Groups (step s packet) rest finalState → Groups s (packet ++ rest) finalState

def consume (pos : 0 < size) (s : α) (xs : Bytes) : Cursor α :=
  let packet := xs.take size
  if packet.length = size then consume pos (step s packet) (xs.drop size)
  else ⟨s,xs⟩
termination_by xs.length
decreasing_by rw [List.length_drop];simp only [packet,List.length_take] at *;omega

def feed (pos : 0 < size) (s : Cursor α) (xs : Bytes) :=
  consume size step pos s.state (s.tail ++ xs)

variable (pos : 0 < size)

theorem consume_spec (s : α) (xs : Bytes) :
    Groups size step s xs (consume size step pos s xs) := by
  rw [consume]
  split
  next full =>
    have next := consume_spec (step s (xs.take size)) (xs.drop size)
    have all := Groups.take (size := size) (step := step) full next
    rwa [List.take_append_drop] at all
  next small =>
    rw [List.length_take] at small
    exact .done (by omega)
termination_by xs.length
decreasing_by rw [List.length_drop];simp only [List.length_take] at *;omega

variable {size step} {s : α} {xs : Bytes} {last : Cursor α}

theorem Groups.result (h : Groups size step s xs last) (p : 0 < size) :
    consume size step p s xs = last := by
  induction h with
  | @done _ rest small =>
    rw [consume]
    simp only [List.length_take,ite_eq_right (by omega : ¬min size rest.length = size)]
  | @take s a b out len _ ih =>
    rw [consume]
    have left : (a ++ b).take size = a := len ▸ List.take_left
    have right : (a ++ b).drop size = b := len ▸ List.drop_left
    simp only [left,len,↓reduceIte,right,ih]

theorem Groups.residual (h : Groups size step s xs last) :
    last.tail.length < size ∧ xs.length%size = last.tail.length := by
  induction h with
  | done small => exact ⟨small,Nat.mod_eq_of_lt small⟩
  | take len _ ih => rw [List.length_append,len,Nat.add_mod_left];exact ih

theorem Groups.more (h : Groups size step s xs last) (p : 0 < size) (ys : Bytes) :
    Groups size step s (xs ++ ys) (feed size step p last ys) := by
  induction h with
  | done => exact consume_spec ..
  | take len _ ih => rw [List.append_assoc];exact .take len ih

theorem feed_append (size : Nat) (step : α → Bytes → α) (p : 0 < size)
    (start : Cursor α) (xs ys : Bytes) :
    feed size step p start (xs ++ ys) = feed size step p (feed size step p start xs) ys := by
  rw [feed,← List.append_assoc]
  exact ((consume_spec size step p _ _).more p ys).result p

theorem bound (size : Nat) (step : α → Bytes → α) (p : 0 < size) (s : α) (xs : Bytes) :
    (consume size step p s xs).tail.length < size :=
  (consume_spec size step p s xs).residual.1

end RCompress.Packets
