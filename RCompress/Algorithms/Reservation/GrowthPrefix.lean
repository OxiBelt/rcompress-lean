import RCompress.Algorithms.Reservation.DemandPrices

namespace RCompress.LZ.Reservation

namespace Buffer

/-- The most recent reservation covers n and its predecessor cannot.
    Zero demand has made no reservations. -/
def Active (n : Nat) : List Nat → Prop
  | [] => n = 0
  | y::xs => top xs < n ∧ n ≤ y

def current : List Nat → Bill
  | [] => empty
  | y::xs => ⟨y,top xs+y,xs.sum+y⟩

variable {v n : Nat} {xs ys : List Nat}

theorem suffix (ok : Steps v (ys++xs)) :
    Steps (top xs) xs ∧ top xs ≤ v := by
  induction ys generalizing v with
  | nil =>
    rw [List.nil_append] at ok
    rw [ok.last]
    exact ⟨ok,Nat.le_refl _⟩
  | cons y ys ih =>
    rw [List.cons_append] at ok
    cases ok with
    | more pre lt =>
      obtain ⟨legal,low⟩ := ih pre
      exact ⟨legal,by omega⟩

theorem activeSize (h : Active n xs) : n ≤ top xs := by
  cases xs with
  | nil => rw [show n = 0 from h];exact Nat.zero_le _
  | cons => exact h.2

theorem fields (xs : List Nat) :
    (current xs).held = top xs ∧ (current xs).writes = xs.sum := by
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys => exact ⟨rfl,by simp [current,Nat.add_comm]⟩

theorem issuedNow (h : Active n xs) : atDemand n xs = current xs := by
  cases xs with
  | nil => rfl
  | cons y ys => rw [atDemand,ite_eq_right (Nat.not_le_of_gt h.1),current]

end Buffer

end RCompress.LZ.Reservation
