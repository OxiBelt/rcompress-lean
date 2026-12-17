import RCompress.Algorithms.Reservation.ClipPaths

namespace RCompress.LZ.Reservation

def Leads (p : Budget) (x y : Nat) := ∃ xs, Valid p x xs ∧ Can p x xs.sum y

variable {p : Budget} {x y : Nat} {xs ys : List Nat}

theorem pivot (best : Best p x xs) :
    Leads p x y ↔ Can p x xs.sum y := by
  refine ⟨?_,fun hit => ⟨xs,best.1,hit⟩⟩
  rintro ⟨alternative,ok,allowed⟩
  exact monotone allowed (best.2 _ ok)

theorem earliest (best : Best p x xs) (allowed : Can p x xs.sum y)
    (before : ∀ i, i < x → ¬ Leads p i y) : Best p y (y::xs) := by
  refine ⟨more best.1 allowed,?_⟩
  intro zs valid
  cases zs with
  | nil =>
    have zero : 0 = y := valid.1.last
    have := allowed.1
    omega
  | cons last rest =>
    have eq : last = y := valid.1.last
    subst last
    obtain ⟨prev,step⟩ := prior valid
    have le : x ≤ top rest := Nat.le_of_not_gt (fun lt => before _ lt ⟨_,prev,step⟩)
    have lower := increasing best prev le
    rw [List.sum_cons,List.sum_cons]
    omega

theorem parentBest (ok : Best p y (y::ys)) : Best p (top ys) ys := by
  obtain ⟨prev,allowed⟩ := prior ok.1
  refine ⟨prev,?_⟩
  intro alt valid
  by_cases cheaper : alt.sum ≤ ys.sum
  · have bound := ok.2 _ (more valid (monotone allowed cheaper))
    rw [List.sum_cons,List.sum_cons] at bound
    omega
  · omega

theorem uniqueParent (a : Best p y (y::xs)) (b : Best p y (y::ys)) : top xs = top ys := by
  have l := a.2 _ b.1
  have r := b.2 _ a.1
  rw [List.sum_cons,List.sum_cons] at l r
  rcases Nat.le_total (top xs) (top ys) with le|le
  · have := increasing (parentBest a) (parentBest b).1 le
    omega
  · have := increasing (parentBest b) (parentBest a).1 le
    omega

theorem unique (a : Best p y xs) (b : Best p y ys) : xs = ys := by
  induction xs generalizing y ys with
  | nil =>
    have low := b.1.1.height
    have zero : 0 = y := a.1.1.last
    exact (List.eq_nil_of_length_eq_zero (by omega)).symm
  | cons x xs ih =>
    have eq : x = y := a.1.1.last
    subst x
    cases ys with
    | nil =>
      have zero : 0 = y := b.1.1.last
      have step := (prior a.1).2.1
      omega
    | cons z ys =>
      have eq : z = y := b.1.1.last
      subst z
      have bound := parentBest a
      rw [uniqueParent a b] at bound
      rw [ih bound (parentBest b)]

end RCompress.LZ.Reservation
