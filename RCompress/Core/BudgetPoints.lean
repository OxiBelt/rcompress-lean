import RCompress.Core.BudgetCurve

namespace RCompress.SeriesCost.Events

def Changes (es : List Drop) (w : Nat) :=
  ∃ e ∈ es, e.peak = w ∧ 0 < e.amount

def Point (s : Summary) (c : Bill) :=
  s.low ≤ c.peak ∧ c.bytes = quote s c.peak ∧
    (c.peak = s.low ∨ Changes s.events c.peak)

variable {es : List Drop} {u w : Nat}

theorem nonincreasing (es : List Drop) (le : u ≤ w) : debt es w ≤ debt es u := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have h : unpaid w e ≤ unpaid u e := by unfold unpaid; split <;> split <;> omega
    exact Nat.add_le_add h ih

theorem strictly (hit : Changes es w) (lt : u < w) : debt es w < debt es u := by
  induction es with
  | nil => simp [Changes] at hit
  | cons e es ih =>
    obtain ⟨a,mem,eq,pos⟩ := hit
    have tail := nonincreasing es (Nat.le_of_lt lt)
    simp only [debt,List.map_cons,List.sum_cons] at tail ⊢
    rcases List.mem_cons.mp mem with rfl|later
    · have h : unpaid w a < unpaid u a := by unfold unpaid; split <;> split <;> omega
      omega
    · have strict := ih ⟨a,later,eq,pos⟩
      unfold debt at strict
      have h : unpaid w e ≤ unpaid u e := by unfold unpaid; split <;> split <;> omega
      omega

theorem unchanged (off : ¬Changes es w) : debt es (w-1) = debt es w := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have old := ih fun ⟨a,mem,q,pos⟩ => off ⟨a,List.mem_cons_of_mem _ mem,q,pos⟩
    have no : ¬(e.peak = w ∧ 0 < e.amount) := fun h => off ⟨e,List.mem_cons_self,h⟩
    have eq : unpaid (w-1) e = unpaid w e := by unfold unpaid; split <;> split <;> omega
    simp only [debt,List.map_cons,List.sum_cons,eq] at old ⊢
    rw [old]

variable {α : Type} {price : α → Bill} {rows : List (List α)} {s : Summary} {c : Bill}

theorem characterize (spec : Valid price rows s) :
    Efficient price rows c ↔ Point s c := by
  constructor
  · rintro ⟨⟨xs,used,e⟩,opt⟩
    have input : Fits price c.peak rows xs := ⟨used,by rw [e]; exact Nat.le_refl _⟩
    obtain ⟨limit,lb⟩ := spec.lower _ _ input
    rw [e] at lb
    obtain ⟨ys,⟨valid,le⟩,cost⟩ := spec.hit _ limit
    have eq := opt _ ⟨_,valid,rfl⟩ ⟨Nat.le_trans (Nat.le_of_eq cost) lb,le⟩
    rw [eq] at cost
    refine ⟨limit,cost,?_⟩
    by_cases base : c.peak = s.low
    · exact .inl base
    by_cases moved : Changes s.events c.peak
    · exact .inr moved
    obtain ⟨zs,⟨ok,less⟩,val⟩ := spec.hit (c.peak-1) (by omega)
    rw [quote,unchanged moved,← quote,← cost] at val
    have same := opt _ ⟨_,ok,rfl⟩ ⟨Nat.le_of_eq val,by omega⟩
    rw [same] at less
    omega
  · rintro ⟨limit,val,kind⟩
    have only (d : Bill) (alt : Feasible price rows d) (le : Covers d c) : d = c := by
      obtain ⟨xs,used,e⟩ := alt
      obtain ⟨room,cost⟩ := spec.lower d.peak xs ⟨used,by rw [e]; exact Nat.le_refl _⟩
      rw [e] at cost
      have equal : d.peak = c.peak := by
        have low := le.2
        by_cases lt : d.peak < c.peak
        · have moved := kind.resolve_left (by omega)
          have := strictly moved lt
          have := le.1
          unfold quote at val cost
          omega
        · omega
      rw [equal,← val] at cost
      have size := Nat.le_antisymm le.1 cost
      cases c;cases d;simp only at equal size;congr
    obtain ⟨ys,⟨used,le⟩,cost⟩ := spec.hit _ limit
    exact ⟨⟨_,used,only _ ⟨_,used,rfl⟩ ⟨Nat.le_of_eq (cost.trans val.symm),le⟩⟩,only⟩

end RCompress.SeriesCost.Events
