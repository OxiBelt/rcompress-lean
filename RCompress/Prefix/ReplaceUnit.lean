import RCompress.Prefix.MassSubset

namespace RCompress.PrefixCode.Edit

/-- Replace a leaf by two widths. A zero first width removes the
    old symbol. The second width belongs at a new final index. -/
def assign (ls : List Nat) (i x y : Nat) := ls.set i x ++ [y]

variable {ls : List Nat} {i x y b : Nat}

theorem assigned (inside : i < ls.length) {j : Nat} (place : j < ls.length) :
    width (assign ls i x y) j = if j = i then x else width ls j := by
  have le : j < (ls.set i x).length := by simpa
  rw [width,assign,List.getElem?_append_left le,List.getElem?_set,ite_eq_left inside]
  by_cases eq : i = j
  · subst i;simp
  · simp [width,eq,Ne.symm eq]

theorem last_assigned (ls : List Nat) (i x y : Nat) :
    width (assign ls i x y) ls.length = y := by
  rw [width,assign,List.getElem?_append_right (by simp)]
  simp

theorem balanced (inside : i < ls.length) (mass : scaledUnit b x+scaledUnit b y =
    scaledUnit b (width ls i)) :
    ((assign ls i x y).map (scaledUnit b)).sum = (ls.map (scaledUnit b)).sum := by
  induction ls generalizing i with
  | nil => contradiction
  | cons z zs ih =>
    cases i with
    | zero =>
      simp only [width,List.getElem?_cons_zero,Option.getD_some] at mass
      simp [assign];omega
    | succ n =>
      have tail := ih (i := n) (Nat.lt_of_succ_lt_succ inside)
        (by simpa [width] using mass)
      change ((z::assign zs n x y).map _).sum = _
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,tail]

theorem assign_small (cap : ∀ u ∈ ls, u ≤ b) (left : x ≤ b) (right : y ≤ b)
    (i : Nat) : ∀ u ∈ assign ls i x y, u ≤ b := by
  induction ls generalizing i with
  | nil => simpa [assign]
  | cons v vs ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp cap
    cases i with
    | zero =>
      simp [assign,left];grind
    | succ n =>
      exact List.forall_mem_cons.mpr ⟨one,ih tail n⟩

theorem preserve_mass (inside : i < ls.length) (cap : ∀ u ∈ ls, u ≤ b)
    (left : x ≤ b) (right : y ≤ b)
    (mass : scaledUnit b x+scaledUnit b y = scaledUnit b (width ls i)) :
    used (assign ls i x y) b = used ls b := by
  rw [← mass_sum (assign_small cap left right _),balanced inside mass,mass_sum cap]

theorem halves {w : Nat} (pos : 0 < w) (openSlot : w < b) :
    scaledUnit b (w+1)+scaledUnit b (w+1) = scaledUnit b w := by
  unfold scaledUnit
  rw [ite_eq_right (by omega : ¬w+1 = 0),ite_eq_right (by omega : ¬w = 0),
    show b-w = (b-(w+1))+1 by omega,Nat.pow_succ]
  omega

end RCompress.PrefixCode.Edit
