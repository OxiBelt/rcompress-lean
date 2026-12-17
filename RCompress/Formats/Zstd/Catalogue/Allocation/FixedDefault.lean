import RCompress.Formats.Zstd.Catalogue.Allocation.CompiledLabels

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

/-- Protect implicit no-dictionary reads. An explicit zero slot instead
    participates in the permutation with its source. -/
def Locked (fs : List Frame) (ids : List Nat) := 0 ∈ requests fs ∧ 0 ∉ ids

instance (fs : List Frame) (ids : List Nat) : Decidable (Locked fs ids) := by
  unfold Locked;infer_instance

def usable (fs : List Frame) (ids pool : List Nat) :=
  if Locked fs ids then pool.filter (· != 0) else pool

def Legal (fs : List Frame) (ids pool : List Nat) (f : Route) :=
  Feasible ids pool f ∧ (Locked fs ids → 0 ∉ ids.map f)

def allocate (fs : List Frame) (ids pool : List Nat) :=
  cached (prepare fs ids (usable fs ids pool))

variable {fs : List Frame} {ids pool : List Nat} {f : Route}

theorem usableIff :
    Feasible ids (usable fs ids pool) f ↔ Legal fs ids pool f := by
  unfold usable Legal Feasible Injects
  split
  next locked =>
    constructor
    · rintro ⟨⟨distinct,sub⟩,same⟩
      refine ⟨⟨⟨distinct,fun _ mem => (List.mem_filter.mp (sub mem)).1⟩,same⟩,?_⟩
      intro _ zero
      have := (List.mem_filter.mp (sub zero)).2
      simp at this
    · rintro ⟨⟨⟨distinct,sub⟩,same⟩,safe⟩
      refine ⟨⟨distinct,?_⟩,same⟩
      intro i mem
      have ne : i ≠ 0 := by intro eq;exact safe locked (eq ▸ mem)
      exact List.mem_filter.mpr ⟨sub mem,by simpa⟩
  next unlocked => simp [unlocked]

theorem allocation (menu : Menu ids (usable fs ids pool)) :
    Legal fs ids pool (allocate fs ids pool) ∧
      ∀ f, Legal fs ids pool f → fieldCost (allocate fs ids pool) fs ≤ fieldCost f fs := by
  rw [allocate,cachedEq]
  exact ⟨usableIff.mp (chosen menu fs),fun _ legal => best menu (usableIff.mpr legal) fs⟩

theorem impossible (small : (usable fs ids pool).length < ids.length) :
    ¬ Legal fs ids pool f := by
  intro h
  obtain ⟨⟨distinct,sub⟩,_⟩ := usableIff.mpr h
  have bound := distinct.length_le_of_subset sub
  rw [List.length_map] at bound
  omega

end RCompress.Zstd.Catalogue.Allocation
