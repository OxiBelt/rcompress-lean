import RCompress.Core.FoldScan

namespace RCompress.Wire.Scanner

/-- Number of bytes still required *after* the next input. Reverse
    storage permits one cons per transition with no length scan. -/
structure Pocket (cap : Nat) where
  left : Nat
  rev : Bytes
  room : left+rev.length < cap

variable {cap n : Nat}

def waiting (n : Nat) (rev : Bytes) (room : n+rev.length ≤ cap) :
    Gate (Pocket cap) Bytes :=
  match n with
  | 0 => .accept rev.reverse
  | k+1 => .need ⟨k,rev,by omega⟩

def pocket (n : Nat) (ok : n ≤ cap) : Scanner (Pocket cap) Bytes where
  start := waiting n [] (by simpa)
  next state x := waiting state.left (x::state.rev) (by
    have := state.room;rw [List.length_cons];omega)

theorem progress (n : Nat) (ok : n ≤ cap) (rev : Bytes) (m : Nat)
    (room : m+rev.length ≤ cap) (xs : Bytes) :
    (pocket n ok).fromState (waiting m rev room) xs =
      if m ≤ xs.length then some (rev.reverse ++ xs.take m,xs.drop m) else none := by
  induction m generalizing rev xs with
  | zero => simp [waiting,accept_eq]
  | succ m ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [waiting,need_eq]
      change (pocket n ok).fromState (waiting m (x::rev) _) xs = _
      rw [ih]
      simp [List.append_assoc]

theorem pocket_eq (ok : n ≤ cap) : (pocket n ok).read = cut n := by
  funext xs
  rw [read,pocket]
  have eq := progress n ok [] n (by simpa) xs
  simpa [pocket,cut,show min n xs.length = n ↔ n ≤ xs.length by omega] using eq

theorem pending_bound (s : Pocket cap) : s.rev.length < cap ∧ 1 ≤ s.left+1 ∧ s.left+1 ≤ cap := by
  have := s.room;omega

end RCompress.Wire.Scanner
