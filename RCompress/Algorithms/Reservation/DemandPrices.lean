import RCompress.Algorithms.Reservation.Reservation

namespace RCompress.LZ.Reservation

/-- Logical bytes resident, live during the last replacement, and
    cumulatively written by materializing the reserved arrays. -/
structure Bill where
  held : Nat
  peak : Nat
  writes : Nat
  deriving Repr,BEq,DecidableEq

def empty : Bill := ⟨0,0,0⟩

def atDemand (n : Nat) : List Nat → Bill
  | [] => empty
  | y::xs =>
    if n ≤ top xs then atDemand n xs else ⟨y,top xs + y,xs.sum + y⟩

variable {x y n v : Nat} {xs : List Nat}

theorem zero (xs : List Nat) : atDemand 0 xs = empty := by
  induction xs <;> simp [atDemand, *]

theorem issued (order : Steps x xs) (higher : x < n) (y : Nat) :
    atDemand n (y::xs) = ⟨y,x+y,xs.sum+y⟩ := by
  simp [atDemand,order.last,Nat.not_le_of_gt higher]

theorem endpoint (order : Steps v xs) :
    (atDemand v xs).held = v ∧ (atDemand v xs).writes = xs.sum := by
  cases order with
  | zero => exact ⟨rfl,rfl⟩
  | more prior lt => rw [issued prior lt,List.sum_cons];simp [Nat.add_comm]

theorem chosenCut (order : Steps v xs) (pos : 0 < n) (room : n ≤ v) :
    ∃ front y rest, xs = front ++ y::rest ∧ Steps y (y::rest) ∧
    top rest < n ∧ n ≤ y ∧ y ≤ v ∧
    atDemand n xs = ⟨y,top rest+y,rest.sum+y⟩ := by
  induction order with
  | zero => omega
  | @more a b prev history lt ih =>
    by_cases early : n ≤ a
    · obtain ⟨h,u,z,eq,valid,less,enough,upper,bill⟩ := ih early
      refine ⟨b::h,u,z,by rw [List.cons_append,← eq],valid,less,enough,by omega,?_⟩
      rw [atDemand,history.last,ite_eq_left early,bill]
    · refine ⟨[],b,prev,rfl,Steps.more history lt,by rw [history.last];omega,room,
        Nat.le_refl _,?_⟩
      rw [issued history (by omega : a < n),history.last]

theorem atLeast (order : Steps v xs) (pos : 0 < n) (room : n ≤ v) :
    n ≤ (atDemand n xs).held ∧ (atDemand n xs).held ≤ v ∧
      (atDemand n xs).peak ≤ (atDemand n xs).writes := by
  obtain ⟨_,_,_,_,valid,_,low,high,bill⟩ := chosenCut order pos room
  cases valid with
  | more prev _ =>
    rw [bill,prev.last]
    exact ⟨low,high,Nat.add_le_add_right prev.cost _⟩

end RCompress.LZ.Reservation
