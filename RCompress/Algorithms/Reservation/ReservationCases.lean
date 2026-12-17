import RCompress.Algorithms.Reservation.OracleMinimum

namespace RCompress.LZ.Reservation

def ceilRate (v d n : Nat) := (v*d+n-1)/n

def price (d n : Nat) (b : Bill) : Bill :=
  ⟨ceilRate b.held d n,ceilRate b.peak d n,ceilRate b.writes d n⟩

def maximum (a b : Bill) : Bill :=
  ⟨max a.held b.held,max a.peak b.peak,max a.writes b.writes⟩

def orders (d : Nat) (xs : List Nat) : List Nat → Bill
  | [] => empty
  | n::ns => maximum (price d n (atDemand n xs)) (orders d xs ns)

def need (d v : Nat) (xs : List Nat) := orders d xs (List.range' 1 v)

theorem scanAll (d : Nat) (xs ns : List Nat) (a : Bill) :
    (orders d xs ns).within a ↔ ∀ n ∈ ns, (price d n (atDemand n xs)).within a := by
  induction ns with
  | nil => simp [orders,Bill.within,empty]
  | cons n ns ih =>
    rw [orders,List.forall_mem_cons,← ih]
    simp only [maximum,Bill.within,Nat.max_le]
    grind

theorem envelope {d v : Nat} {xs : List Nat} (ok : Steps v xs) (pos : 0 < d) (b : Bill) :
    (need d v xs).within b ↔ Valid (ratio b.held b.peak b.writes d pos) v xs := by
  rw [need,scanAll,Valid,and_iff_right ok]
  have next (n : Nat) (live : 0 < n) : (price d n (atDemand n xs)).within b ↔
      (atDemand n xs).within ((ratio b.held b.peak b.writes d pos).cap n) := by
    rw [meets]
    simp only [price,Bill.within,ceilRate,Nat.div_le_iff_le_mul live]
    omega
  simp only [List.mem_range'_1]
  constructor
  · exact fun highs n first last => (next n first).mp (highs n ⟨first,by omega⟩)
  · exact fun highs n range => (next n range.1).mpr (highs n range.1 (by omega))

def efficient (d v : Nat) (b : Bill) :=
  (schedules v).all fun xs => decide ((need d v xs).within b → need d v xs = b)

theorem exactFront (d v : Nat) (b : Bill) : efficient d v b ↔
    ∀ xs, Steps v xs → (need d v xs).within b → need d v xs = b := by
  simp only [efficient,List.all_eq_true,allSteps,decide_eq_true_eq]

def frontier (d v : Nat) :=
  let bills := (schedules v).map (need d v)
  bills.filter fun b => bills.all (fun c => decide (c.within b → c = b))

theorem member (d v : Nat) (b : Bill) :
    b ∈ frontier d v ↔ (∃ xs, Steps v xs ∧ need d v xs = b) ∧
      ∀ xs, Steps v xs → (need d v xs).within b → need d v xs = b := by
  simp only [frontier,List.mem_filter,List.mem_map,allSteps,List.all_eq_true,decide_eq_true_eq]
  grind

end RCompress.LZ.Reservation
