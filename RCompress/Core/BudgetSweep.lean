import RCompress.Core.BudgetSort

namespace RCompress.SeriesCost.Events

/-- Descending order. Emit the current bill only on the first
    encounter at this peak. Charge every tied event to the next
    smaller window. -/
def walk (low bytes stop : Nat) : List Drop → List Bill
  | [] => [⟨bytes,low⟩]
  | e :: es =>
    let tail := walk low (bytes+e.amount) e.peak es
    if e.peak < stop then ⟨bytes,e.peak⟩ :: tail else tail

variable {m base stop : Nat} {e : Drop} {es : List Drop} {c : Bill}

theorem paid {w : Nat} (le : ∀ a ∈ es, a.peak ≤ w) : debt es w = 0 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    obtain ⟨cap,more⟩ := List.forall_mem_cons.mp le
    have eq : unpaid w a = 0 := ite_eq_right (Nat.not_lt.mpr cap)
    have h := ih more
    simp only [debt,List.map_cons,List.sum_cons,eq,Nat.zero_add] at h ⊢
    exact h

theorem step_point (first : m < e.peak ∧ 0 < e.amount)
    (desc : ∀ a ∈ es, a.peak ≤ e.peak) :
    Point ⟨m,base,e::es⟩ c ↔
      c = ⟨base,e.peak⟩ ∨
      Point ⟨m,base+e.amount,es⟩ c ∧ c.peak < e.peak := by
  have clear : debt (e::es) e.peak = 0 :=
    paid (List.forall_mem_cons.mpr ⟨Nat.le_refl _,desc⟩)
  by_cases same : c.peak = e.peak
  · cases c
    simp only at same
    simp only [Point,quote,same,clear,Nat.add_zero,Bill.mk.injEq,Changes,
      List.mem_cons] at *
    grind
  by_cases lt : c.peak < e.peak
  · have eq : debt (e::es) c.peak = e.amount + debt es c.peak := by
      simp [debt,unpaid,lt]
    have no : c ≠ ⟨base,e.peak⟩ := by intro h; cases h; contradiction
    have change : Changes (e::es) c.peak ↔ Changes es c.peak := by
      simp only [Changes,List.mem_cons]; grind
    simp only [Point,quote,eq,change,no,lt,false_or,and_true,Nat.add_assoc]
  · have no : c ≠ ⟨base,e.peak⟩ := by intro h; cases h; contradiction
    have off : ¬Changes (e::es) c.peak := by
      rintro ⟨a,h,eq,_⟩
      rcases List.mem_cons.mp h with rfl|tail
      · omega
      · have := desc _ tail;omega
    simp [Point,no,lt,off]
    omega

theorem sweep_iff (order : Ordered es) (pos : Positive m es)
    (room : m < stop) (cap : ∀ e ∈ es, e.peak ≤ stop) :
    c ∈ walk m base stop es ↔ Point ⟨m,base,es⟩ c ∧ c.peak < stop := by
  induction es generalizing base stop with
  | nil =>
    cases c
    simp [walk,Point,Changes,quote,debt]
    omega
  | cons e es ih =>
    obtain ⟨desc,sorted⟩ := List.pairwise_cons.mp order
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp pos
    have le := cap e List.mem_cons_self
    rw [walk,step_point first desc]
    split
    · rw [List.mem_cons,ih sorted rest first.1 desc]
      grind
    · rw [ih sorted rest first.1 desc]
      grind

theorem length (m base stop : Nat) (es : List Drop) :
    (walk m base stop es).length ≤ es.length + 1 := by
  induction es generalizing base stop with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have := ih (base+e.amount) e.peak
    simp only [walk,List.length_cons]
    split
    · rw [List.length_cons]; omega
    · omega

end RCompress.SeriesCost.Events
