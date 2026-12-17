import RCompress.Algorithms.Reservation.ScanAccounting

namespace RCompress.LZ.Reservation

namespace Plan

/-- Follow predecessors with a tail-recursive loop. The result lists
    events in execution order, suitable for a forward consumer. -/
def collect (t : Table) (i : Nat) (acc : List Nat) : Nat → List Nat
  | 0 => acc
  | k+1 => if i = 0 then acc else collect t (row t i).parent (i::acc) k

def events (t : Table) (v : Nat) := collect t v [] v

variable {p : Budget} {t : Table} {k v : Nat} {xs : List Nat}

theorem chain (ok : Correct p t) (inside : v < t.size) (best : Best p v xs)
    (fuel : xs.length ≤ k) (acc : List Nat) :
    collect t v acc k = xs.reverse ++ acc := by
  induction k generalizing v xs acc with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fuel)
    rw [eq,collect];rfl
  | succ k ih =>
    cases xs with
    | nil =>
      have z : 0 = v := best.1.1.last
      simp [collect,← z]
    | cons x xs =>
      have eq : x = v := best.1.1.last
      subst x
      have lt := (prior best.1).2.1
      rw [collect,ite_eq_right (by omega),exactEntry ok inside best]
      change collect t (top xs) (v::acc) k = _
      rw [List.length_cons] at fuel
      rw [ih (by omega) (parentBest best) (by omega),List.reverse_cons,List.append_assoc]
      rfl

theorem recover (ok : Correct p t) (inside : v < t.size) (best : Best p v xs) :
    events t v = xs.reverse := by
  rw [events,chain ok inside best best.1.1.height,List.append_nil]

theorem reconstruction (ok : Correct p t) (inside : v < t.size) :
    Best p v (events t v).reverse ∧ (events t v).length ≤ v ∧
      (events t v).sum = (row t v).spent := by
  obtain ⟨xs,best,eq⟩ := ok _ inside
  rw [recover ok inside best,List.reverse_reverse,List.length_reverse,List.sum_reverse,eq]
  exact ⟨best,best.1.1.height,rfl⟩

end Plan

end RCompress.LZ.Reservation
