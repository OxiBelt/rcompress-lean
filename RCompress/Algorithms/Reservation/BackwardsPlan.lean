import RCompress.Algorithms.Reservation.InverseSlope

namespace RCompress.LZ.Reservation

namespace Inverse

/-- Emit the chronological event list in one descending walk. The
    explicit fuel is a sound upper bound even for unit growth. -/
def walk (h p d : Nat) (y : Nat) (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k+1 => if y = 0 then acc else walk h p d (parent h p d y) (y::acc) k

def forward (h p d v : Nat) := walk h p d v [] v

def path (h p d v : Nat) := (forward h p d v).reverse

variable {h p d v k : Nat}

theorem walk_eq (pos : 0 < d) (room : d ≤ factor h p d)
    (time : v ≤ k) (xs : List Nat) :
    walk h p d v xs k = forward h p d v ++ xs := by
  induction v using Nat.strongRecOn generalizing k xs with
  | ind v ih =>
    cases v with
    | zero => cases k <;> rfl
    | succ v =>
      cases k with
      | zero => omega
      | succ k =>
        have smaller := (contract pos room (Nat.succ_pos v)).2
        have front := ih _ smaller (by omega : parent h p d v.succ ≤ v) [v+1]
        rw [forward,walk,walk]
        simp only [Nat.succ_ne_zero,↓reduceIte]
        rw [front,ih _ smaller (by omega : parent h p d v.succ ≤ k),List.append_assoc]
        rfl

theorem beginPath (h p d : Nat) : path h p d 0 = [] := rfl

theorem splitPath (pos : 0 < d) (room : d ≤ factor h p d) (live : 0 < v) :
    path h p d v = v::path h p d (parent h p d v) := by
  cases v with
  | zero => omega
  | succ v =>
    have smaller := (contract pos room live).2
    have front := walk_eq pos room (Nat.le_of_lt_succ smaller) [v+1]
    unfold path
    rw [forward,walk,ite_eq_right (by omega),front,List.reverse_append]
    rfl

theorem order (pos : 0 < d) (room : d ≤ factor h p d) (v : Nat) :
    Steps v (path h p d v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;exact .zero
    · have lt := (contract pos room live).2
      rw [splitPath pos room live]
      exact .more (ih _ lt) lt

end Inverse

end RCompress.LZ.Reservation
