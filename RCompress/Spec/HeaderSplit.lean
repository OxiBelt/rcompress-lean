import RCompress.Spec.HeaderRuns

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic

def span (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => if w = x then span w xs + 1 else 0

variable {w n : Nat} {p : Prices} {xs ys : List Nat} {prev next : Option Nat}
  {rs ss : List Run} {r : Run}

theorem span_iff : n ≤ span w xs ↔ ∃ rest, xs = List.replicate n w ++ rest := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp [span,List.replicate_succ]
    | cons x xs =>
      rw [span,List.replicate_succ]
      by_cases eq : w = x
      · subst x;simp [ih]
      · simp [eq,Ne.symm eq]

theorem span_replicate (w n : Nat) (xs : List Nat) :
    span w (List.replicate n w ++ xs) = n+span w xs := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,span,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem span_stop (ne : xs.head? ≠ some w) : span w xs = 0 := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    have diff : w ≠ y := by intro h;subst w;exact ne rfl
    simp [span,diff]

theorem Plan.append (h : Plan p prev xs rs) (tail : Plan p (xs.getLast?.or prev) ys ss) :
    Plan p prev (xs ++ ys) (rs ++ ss) := by
  induction h with
  | empty => exact tail
  | @step prev r xs rs ok _ ih =>
    rw [List.getLast?_append,List.getLast?_replicate,ite_eq_right (Nat.ne_of_gt r.positive)] at tail
    have eq : (xs.getLast?.or (some (r.value prev))).or prev = xs.getLast?.or (some (r.value prev)) :=
      by cases xs.getLast? <;> rfl
    rw [eq] at tail
    rw [List.append_assoc,List.cons_append]
    exact .step ok (ih tail)

/-- The first command of a changed width cannot be code 16.
    Thus the initial predecessor can be reset just at real changes. -/
theorem Plan.changed (h : Plan p prev (w::xs) rs) (before : prev ≠ some w) :
    Plan p next (w::xs) rs := by
  obtain ⟨r,tail,rest,rfl,ok,value,rfl,later⟩ := h.start
  have no : r.symbol ≠ 16 := by
    intro eq
    have existsPrev := ok.2.1.2.resolve_left (by simp [eq])
    obtain ⟨v,ep⟩ := Option.ne_none_iff_exists'.mp existsPrev
    simp [Run.value,eq,ep] at value
    exact before (ep.trans (congrArg some value))
  have same : r.value next = w := by simpa [Run.value,no] using value
  have legal : Allowed p next r := ⟨ok.1,⟨ok.2.1.1,.inl no⟩,ok.2.2⟩
  have next := Plan.step legal (xs := tail) (rs := rest) (by rw [same];exact later)
  rw [same,show r.count = r.count-1+1 by have := r.positive;omega,
    List.replicate_succ,List.cons_append] at next
  exact next

theorem Plan.split (ok : Plan p prev (List.replicate n w ++ xs) rs) (pos : 0 < n)
    (changeAt : xs.head? ≠ some w) :
    ∃ a b, rs = a ++ b ∧ Plan p prev (List.replicate n w) a ∧ Plan p (some w) xs b := by
  induction rs generalizing prev n with
  | nil =>
    generalize h : List.replicate n w ++ xs = input at ok
    cases ok
    have := congrArg List.length h
    simp at this
    omega
  | cons r rs ih =>
    generalize h : List.replicate n w ++ xs = input at ok
    cases ok with
    | step valid tail =>
      have value : r.value prev = w := by
        have hd := congrArg List.head? h
        rw [show n = n-1+1 by omega,show r.count = r.count-1+1 by have := r.positive;omega,
          List.replicate_succ,List.replicate_succ] at hd
        simpa using hd.symm
      rw [value] at h tail
      have bound := congrArg (span w) h
      rw [span_replicate,span_replicate,span_stop changeAt] at bound
      have eq : n = r.count + (n-r.count) := by omega
      rw [eq,← List.replicate_append_replicate,List.append_assoc] at h
      have cancel := List.append_cancel_left h
      rw [← cancel] at tail
      have cons {cs : List Run} (rest : Plan p (some w) (List.replicate (n-r.count) w) cs) :
          Plan p prev (List.replicate n w) (r::cs) := by
        have joined := Plan.step valid (xs := List.replicate (n-r.count) w) (rs := cs)
          (by rw [value];exact rest)
        rwa [value,List.replicate_append_replicate,← eq] at joined
      by_cases done : n-r.count = 0
      · refine ⟨[r],rs,rfl,cons (by rw [done];exact .empty _),?_⟩
        simpa [done] using tail
      · obtain ⟨a,b,rfl,head,last⟩ := ih tail (by omega)
        exact ⟨r::a,b,rfl,cons head,last⟩

end RCompress.Deflate.Describe
