import Init

namespace RCompress

inductive Related {α β : Type} (r : α → β → Prop) : List α → List β → Prop where
  | nil : Related r [] []
  | cons {a b xs ys} : r a b → Related r xs ys → Related r (a::xs) (b::ys)

namespace Related

variable {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}

theorem length (rel : Related r xs ys) : xs.length = ys.length := by
  induction rel <;> simp [*]

theorem at_left (rel : Related r xs ys) {x : α} (mem : x ∈ xs) : ∃ y ∈ ys, r x y := by
  induction rel with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst x;exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨_,m,v⟩ := ih tail
      exact ⟨_,List.mem_cons_of_mem _ m,v⟩

theorem at_right (rel : Related r xs ys) {y : β} (mem : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction rel with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst y;exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨_,m,v⟩ := ih tail
      exact ⟨_,List.mem_cons_of_mem _ m,v⟩

theorem mapM {f : α → Option β} (ok : ∀ x y, f x = some y ↔ r x y) :
    xs.mapM f = some ys ↔ Related r xs ys := by
  constructor
  · intro e
    induction xs generalizing ys with
    | nil => cases e;exact .nil
    | cons a xs ih =>
      rw [List.mapM_cons] at e
      obtain ⟨b,head,more⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      exact .cons ((ok ..).mp head) (ih tail)
  · intro rel
    induction rel with
    | nil => rfl
    | cons h _ ih =>
      rw [List.mapM_cons]
      simp only [Option.bind_eq_bind,(ok ..).mpr h,Option.bind_some,ih,Option.pure_def]

end Related
end RCompress
