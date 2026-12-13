import Init

/-! A stable sort commutes with any partial transformation preserving
the sort key on successful elements. -/
namespace RCompress.Fee

variable {α β : Type}

def le (p : α → Nat) (a b : α) := decide (p a ≤ p b)
def order (p : α → Nat) (xs : List α) := xs.mergeSort (le p)

theorem trans (p : α → Nat) (a b c : α) (x : le p a b = true) (y : le p b c = true) :
    le p a c = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true x) (of_decide_eq_true y))

theorem total (p : α → Nat) (a b : α) : (le p a b || le p b a) = true := by
  simp [le];omega

theorem splits (p : α → Nat) (x : α) (xs : List α) :
    ∃ before after, order p (x::xs) = before ++ x::after ∧ order p xs = before ++ after ∧
      (∀ y ∈ before, p y < p x) ∧ (∀ y ∈ after, p x ≤ p y) := by
  obtain ⟨a,b,full,tail,low⟩ := List.mergeSort_cons (trans p) (total p) x xs
  have sorted := List.pairwise_mergeSort (trans p) (total p) (x::xs)
  rw [full,List.pairwise_append,List.pairwise_cons] at sorted
  refine ⟨a,b,full,tail,?_,?_⟩
  · simpa [le] using low
  · simpa [le] using sorted.2.1.1

theorem unique {p : α → Nat} {x : α} {u v : List α} (lo : ∀ y ∈ u, p y < p x)
    (hi : ∀ y ∈ v, p x ≤ p y) :
    (u++v).takeWhile (fun y => decide (p y < p x)) = u ∧
    (u++v).dropWhile (fun y => decide (p y < p x)) = v := by
  have pass : ∀ y ∈ u, decide (p y < p x) = true := fun y h => decide_eq_true (lo y h)
  rw [List.takeWhile_append_of_pos pass,List.dropWhile_append_of_pos pass]
  cases v with
  | nil => simp
  | cons z zs =>
    have no := Nat.not_lt_of_ge (hi z List.mem_cons_self)
    simp [no]

theorem splice {p : α → Nat} {x : α} {xs u v : List α}
    (parts : order p xs = u++v) (lo : ∀ y ∈ u, p y < p x) (hi : ∀ y ∈ v, p x ≤ p y) :
    order p (x::xs) = u ++ x::v := by
  obtain ⟨a,b,full,tail,low,high⟩ := splits p x xs
  obtain ⟨l,r⟩ := unique low high
  rw [← tail,parts,(unique lo hi).1] at l
  rw [← tail,parts,(unique lo hi).2] at r
  rw [l,r,full]

theorem commute (p : α → Nat) (q : β → Nat) (f : α → Option β) (xs : List α)
    (preserves : ∀ a b, f a = some b → p a = q b) :
    (order p xs).filterMap f = order q (xs.filterMap f) := by
  induction xs with
  | nil => simp [order]
  | cons x xs ih =>
    obtain ⟨a,b,full,tail,low,high⟩ := splits p x xs
    rw [tail,List.filterMap_append] at ih
    rw [full,List.filterMap_append,List.filterMap_cons,List.filterMap_cons]
    cases ok : f x with
    | none => exact ih
    | some y =>
      symm
      apply splice ih.symm
      · intro k mem
        obtain ⟨j,hit,h⟩ := List.mem_filterMap.mp mem
        rw [← preserves j _ h,← preserves x _ ok]
        exact low _ hit
      · intro k mem
        obtain ⟨j,hit,h⟩ := List.mem_filterMap.mp mem
        rw [← preserves j _ h,← preserves x _ ok]
        exact high _ hit

/-- Compute the key at most once per input element. -/
def cached (p : α → Nat) (xs : List α) :=
  (order Prod.fst (xs.map (fun x => (p x,x)))).map Prod.snd

theorem cached_eq (p : α → Nat) (xs : List α) : cached p xs = order p xs := by
  let decorate := fun x => (p x,x)
  have eq : (order p xs).map decorate = order Prod.fst (xs.map decorate) :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  change (order Prod.fst (xs.map decorate)).map Prod.snd = _
  rw [← eq,List.map_map];simp [Function.comp_def,decorate]

end RCompress.Fee
