import RCompress.Spec.CycleMeaning
import RCompress.Cost.CycleOptimum

namespace RCompress.LZ.Rotate

def Universal (w d n c : Nat) (write : Nat → Bool) :=
  ∀ (h older : Bytes), h.length = w → older.length = d-w →
  ∀ y < w, write y = false →
    (retain w (result h older d n))[logical w c y]? = h[y]?

def mark (w y : Nat) : Bytes := (List.range w).map fun x => if x = y then 1 else 0

variable {w d n c y : Nat} {write : Nat → Bool}

theorem marked (w y i k : Nat) :
    fetch (mark w y) (List.replicate k 0) i =
      if i < w ∧ i = y then 1 else 0 := by
  simp only [fetch,mark,List.length_map,List.length_range]
  split
  next low => simp [low]
  next atEnd =>
    rw [List.getElem?_replicate]
    split <;> simp [atEnd]

theorem forced (pos : 0 < d) (cur : c < w) :
    Universal w d n c write ↔ ∀ y < w, write y = false → reuse w d n c y := by
  constructor
  · intro all y room free
    have len : (mark w y).length = w := by simp [mark]
    have agree := all (mark w y) (List.replicate (d-w) 0) len List.length_replicate y room free
    rw [target len List.length_replicate pos _ (inverse' cur room).1,marked] at agree
    simp only [mark,List.getElem?_map,List.getElem?_range room,Option.map_some,↓reduceIte,
      Option.some.injEq] at agree
    rw [reuse,decide_eq_true_eq]
    split at agree
    next yes => exact yes.2
    · contradiction
  · intro given h older full size y room free
    rw [target full size pos _ (inverse' cur room).1,of_decide_eq_true (given y room free),
      fetch,ite_eq_left (by omega : y < h.length),List.getElem?_eq_getElem (by omega : y < h.length)]
    rfl

theorem charges (cover : ∀ y < w, write y = false → reuse w d n c y) :
    cost w d n c ≤ (List.range w).countP write := by
  have bound (xs : List Nat) (inside : ∀ y ∈ xs, y < w) :
      xs.length ≤ xs.countP write + xs.countP (reuse w d n c) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨here,more⟩ := List.forall_mem_cons.mp inside
      have := ih more
      rw [List.length_cons,List.countP_cons,List.countP_cons]
      cases eq : write x with
      | true => simp only [↓reduceIte];omega
      | false => rw [cover x here eq];simp;omega
  have h := bound (List.range w) (fun _ mem => List.mem_range.mp mem)
  rw [List.length_range] at h
  unfold cost kept;omega

theorem barrier (pos : 0 < d) (cur : c < w) (real : Universal w d n c write) :
    optimum w d n ≤ (List.range w).countP write :=
  Nat.le_trans (lower pos cur n) (charges ((forced pos cur).mp real))

end RCompress.LZ.Rotate
