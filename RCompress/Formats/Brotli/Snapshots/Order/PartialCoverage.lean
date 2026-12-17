import RCompress.Formats.Brotli.Snapshots.Order.ActiveRewards
import RCompress.Formats.Brotli.Snapshots.Order.EarlierSubset

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

/-- The first k bits need only be included. Higher bits must agree. -/
def fits (k required m : Nat) : Bool :=
  contains required m && (required >>> k == m >>> k)

variable {x m k n : Nat}

theorem coords : fits k x m ↔
    ∀ i, (x.testBit i → m.testBit i) ∧ (k ≤ i → x.testBit i = m.testBit i) := by
  simp only [fits,contains,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨inc,high⟩ i
    constructor
    · intro on
      have eq := congrArg (fun v => Nat.testBit v i) inc
      simpa [on] using eq
    · intro lo
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
      simpa [Nat.testBit_shiftRight] using congrArg (fun v => Nat.testBit v j) high
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases on : x.testBit i
      · simp [on,(h i).1 on]
      · simp [on]
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
      exact (h _).2 (by omega)

@[simp] theorem initial (x m : Nat) : fits 0 x m ↔ x = m := by
  constructor
  · intro h
    exact Nat.eq_of_testBit_eq fun i => (coords.mp h i).2 (Nat.zero_le _)
  · rintro rfl
    exact coords.mpr fun _ => ⟨id,fun _ => rfl⟩

theorem final (a : x < 2^n) (b : m < 2^n) : fits n x m = contains x m := by
  simp [fits,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt a,Nat.div_eq_of_lt b]

theorem lower (k x m : Nat) :
    fits k x m ↔ fits (k+1) x m ∧ x.testBit k = m.testBit k := by
  rw [coords,coords]
  constructor
  · intro h
    exact ⟨fun i => ⟨(h i).1,fun _ => (h i).2 (by omega)⟩,(h k).2 (Nat.le_refl _)⟩
  · rintro ⟨h,e⟩ i
    refine ⟨(h i).1,fun le => ?_⟩
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact e
    · exact (h i).2 lt

theorem cleared (on : m.testBit k) :
    fits k x (drop m k) ↔ fits (k+1) x m ∧ x.testBit k = false := by
  rw [coords,coords]
  have off : (drop m k).testBit k = false := by simp [drop,on]
  have other (i : Nat) (ne : k ≠ i) : (drop m k).testBit i = m.testBit i := by
    simp [drop,Nat.testBit_two_pow_of_ne ne]
  constructor
  · intro h
    refine ⟨fun i => ?_,((h k).2 (Nat.le_refl _)).trans off⟩
    by_cases same : k = i
    · subst i;exact ⟨fun _ => on,by omega⟩
    · rw [←other i same]
      exact ⟨(h i).1,fun _ => (h i).2 (by omega)⟩
  · rintro ⟨h,e⟩ i
    by_cases same : k = i
    · subst i;simp [e,off]
    · rw [other i same]
      exact ⟨(h i).1,fun _ => (h i).2 (by omega)⟩

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
