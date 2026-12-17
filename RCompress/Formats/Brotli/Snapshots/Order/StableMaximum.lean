import RCompress.Formats.Brotli.Snapshots.Order.WitnessOrder

namespace RCompress.Brotli.Snapshots.OrderDP

structure Link where
  total : Nat
  label : Nat
  deriving Repr, BEq, DecidableEq

def link (c : Cell) : Link := ⟨c.total,c.rev.headD 0⟩

def choose (bonus : Nat) (xs : List Nat) (get : Nat → Nat) : Link :=
  if h : xs = [] then ⟨0,0⟩
  else let i := xs.maxOn get h; ⟨bonus+get i,i⟩

theorem stable {xs : List Nat} {f g : Nat → Nat} (live : xs ≠ [])
    (agree : ∀ i ∈ xs, f i = g i) : xs.maxOn f live = xs.maxOn g live := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.maxOn_cons,List.maxOn_cons]
    by_cases h : xs = []
    · simp [h]
    rw [dite_eq_right h,dite_eq_right h,ih h (fun i hit => agree _ (List.mem_cons_of_mem x hit))]
    have left := agree x List.mem_cons_self
    have right := agree _ (List.mem_cons_of_mem x (List.maxOn_mem (xs := xs) (f := g) (h := h)))
    unfold maxOn minOn
    rw [left,right]

theorem consistent (bonus : Nat) (xs : List Nat) {get : Nat → Nat} {prev : Nat → Cell}
    (agree : ∀ i ∈ xs, get i = (prev i).total) :
    choose bonus xs get = link (extend bonus xs prev) := by
  by_cases h : xs = []
  · subst xs;rfl
  · have eq := stable (f := get) (g := fun i => (prev i).total) h agree
    have hit : xs.maxOn (fun i => (prev i).total) h ∈ xs := List.maxOn_mem
    simp only [choose,extend,dite_eq_right h,link,prior,eq,agree _ hit,List.headD_cons]

end RCompress.Brotli.Snapshots.OrderDP
