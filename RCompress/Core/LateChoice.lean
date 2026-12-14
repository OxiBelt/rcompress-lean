import Std

namespace RCompress.Late

variable {α β : Type}

theorem distribute (fee : α → Nat) (write : α → β) (price : β → Nat)
    (a : α) (xs : List α) (paid : ∀ x ∈ a::xs, fee x = price (write x)) :
    write ((a::xs).minOn fee (by simp)) =
      (write a :: xs.map write).minOn price (by simp) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b ts ih =>
    obtain ⟨x,y,z⟩ := (show fee a = price (write a) ∧ fee b = price (write b) ∧
        ∀ u ∈ ts, fee u = price (write u) from by
          simpa only [List.forall_mem_cons] using paid)
    rw [List.map_cons,List.minOn_cons_cons,List.minOn_cons_cons]
    simp only [minOn,x,y]
    split
    next => exact ih a (List.forall_mem_cons.mpr ⟨x,z⟩)
    next => exact ih b (List.forall_mem_cons.mpr ⟨y,z⟩)

end RCompress.Late
