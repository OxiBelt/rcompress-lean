import RCompress.Core.Bytes

namespace RCompress.Wire.Observation

/-- A partial observation of a fixed-length byte array. -/
def Agree (s : List Nat) (a b : Bytes) := ∀ i ∈ s, a[i]? = b[i]?

def Certificate {α : Type} (f : Bytes → α) (a : Bytes) (s : List Nat) : Prop :=
  ∀ b, b.length = a.length → Agree s a b → f b = f a

variable {α : Type} {f : Bytes → α} {a b : Bytes} {s : List Nat}

theorem necessary (ok : Certificate f a s) {i : Nat}
    (sensitive : f (a.modify i (fun x => if x = 0 then 1 else 0)) ≠ f a) :
    i ∈ s := by
  apply Classical.byContradiction
  intro no
  apply sensitive
  refine ok _ (List.length_modify ..) ?_
  intro j mem
  have ne : i ≠ j := by intro eq;subst j;contradiction
  simp [ne]

theorem altered {i : Nat} (bound : i < a.length) :
    a[i]? ≠ (a.modify i (fun x => if x = 0 then 1 else 0))[i]? := by
  rw [List.getElem?_modify_eq,List.getElem?_eq_getElem bound]
  change some a[i] ≠ some (if a[i] = 0 then 1 else 0)
  split
  next zero => simp [zero]
  next other => simp [other]

theorem first {n : Nat} (ok : Agree (List.range n) a b) :
    a.take n = b.take n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take,List.getElem?_take]
  split
  next lt => exact ok i (List.mem_range.mpr lt)
  next => rfl

theorem skip {n : Nat} (ok : Agree (s.map (n+·)) a b) :
    Agree s (a.drop n) (b.drop n) := by
  intro i mem
  rw [List.getElem?_drop,List.getElem?_drop]
  exact ok _ (List.mem_map.mpr ⟨i,mem,rfl⟩)

theorem both {t : List Nat} : Agree (s++t) a b ↔ Agree s a b ∧ Agree t a b := by
  simp [Agree,or_imp,forall_and]

end RCompress.Wire.Observation
