import RCompress.Core.BudgetPoints

namespace RCompress.SeriesCost.Events

def natural (m : Nat) (e : Drop) := decide (m < e.peak ∧ 0 < e.amount)
def before (a b : Drop) := decide (b.peak ≤ a.peak)
def arrange (s : Summary) := (s.events.filter (natural s.low)).mergeSort before

def Ordered (es : List Drop) := es.Pairwise (fun a b => b.peak ≤ a.peak)
def Positive (m : Nat) (es : List Drop) := ∀ e ∈ es, m < e.peak ∧ 0 < e.amount

theorem descending (s : Summary) : Ordered (arrange s) := by
  have sorted := List.pairwise_mergeSort (le := before)
    (fun a b c => by simp only [before,decide_eq_true_eq]; omega)
    (fun a b => by simp only [before,Bool.or_eq_true,decide_eq_true_eq]; omega)
    (s.events.filter (natural s.low))
  simpa only [arrange,Ordered,before,decide_eq_true_eq] using sorted

theorem mem {e : Drop} {s : Summary} :
    e ∈ arrange s ↔ e ∈ s.events ∧ s.low < e.peak ∧ 0 < e.amount := by
  rw [arrange,(List.mergeSort_perm ..).mem_iff,List.mem_filter,natural,decide_eq_true_eq]

theorem positive (s : Summary) : Positive s.low (arrange s) :=
  fun _ h => (mem.mp h).2

theorem size (s : Summary) : (arrange s).length ≤ s.events.length :=
  Nat.le_trans (Nat.le_of_eq (List.mergeSort_perm ..).length_eq) (List.length_filter_le ..)

theorem perm {xs ys : List Drop} (p : xs.Perm ys) (w : Nat) :
    debt xs w = debt ys w := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ + ·) ih
  | swap => simp [debt,Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

theorem drop_zeros {m w : Nat} (valid : m ≤ w) (es : List Drop) :
    debt (es.filter (natural m)) w = debt es w := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons]
    split
    · exact congrArg (_ + ·) ih
    next no =>
      rw [natural,decide_eq_true_eq] at no
      have eq : unpaid w e = 0 := by unfold unpaid; split <;> omega
      simp only [debt,List.map_cons,List.sum_cons,eq,Nat.zero_add] at ih ⊢
      exact ih

theorem equivalent {s : Summary} {c : Bill} :
    Point ⟨s.low,s.base,arrange s⟩ c ↔ Point s c := by
  simp only [Point,quote]
  by_cases ok : s.low ≤ c.peak
  · have eq := perm (List.mergeSort_perm (s.events.filter (natural s.low)) before) c.peak
    rw [drop_zeros ok] at eq
    rw [arrange,eq,← arrange]
    simp only [Changes,mem]
    grind
  · simp [ok]

end RCompress.SeriesCost.Events
