import RCompress.Algorithms.Waves.SpanFilter

namespace RCompress.LZ.Wave.Preference

variable {α : Type} (g : Preference α) (f : α → Nat)

def mass (f : α → Nat) (xs : List α) := (xs.map f).sum

theorem head (x : α) (xs : List α) : mass f (x::xs) = f x + mass f xs := rfl

theorem mass_put (x : α) (xs : List α) :
    mass f (g.put x xs) ≤ f x+mass f xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [put,head]
    split
    · rw [head];omega
    · split
      · omega
      · rw [head];omega

theorem mass_prune (xs : List α) : mass f (g.prune xs) ≤ mass f xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (g.mass_put f x _) (Nat.add_le_add_left ih _)

end RCompress.LZ.Wave.Preference

namespace RCompress.LZ.Wave.Joint.Spans

def size (s : Span) := s.tokens.length

theorem extent (s : Span) : size s = s.hi+1-s.lo := by
  simp [size,Span.tokens]

theorem lengths (xs : List Span) : (xs.flatMap Span.tokens).length =
    Preference.mass size xs := by
  rw [List.length_flatMap,Preference.mass]
  rfl

theorem eligible (s : Span) (cap : Nat) :
    s.tokens.filter (fits cap) =
      if s.distance ≤ cap then s.tokens else [] := by
  by_cases yes : s.distance ≤ cap
  · rw [ite_eq_left yes]
    apply List.filter_eq_self.mpr
    intro x hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact decide_eq_true yes
  · rw [ite_eq_right yes]
    apply List.filter_eq_nil_iff.mpr
    intro x hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    simp [fits,yes]

theorem selection (xs : List Span) (cap : Nat) :
    (xs.flatMap Span.tokens).filter (fits cap) =
    (xs.filter (fun s => decide (s.distance ≤ cap))).flatMap Span.tokens := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.flatMap_cons,List.filter_append,eligible,ih,List.filter_cons]
    by_cases room : s.distance ≤ cap <;> simp [room]

theorem baseline (a : Graph) (cap i : Nat) :
    admitted a cap i = literals a i ++ (allowed a cap i).flatMap Span.tokens := by
  rw [admitted,Graph.edges,List.filter_append,selection]
  have ok : (literals a i).filter (fits cap) = literals a i := by
    apply List.filter_eq_self.mpr
    intro t hit
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hit
    rfl
  exact congrArg (· ++ (allowed a cap i).flatMap Span.tokens) ok

end RCompress.LZ.Wave.Joint.Spans

namespace RCompress.LZ.Wave.Joint.Spans

variable {a : Graph} {cap w i : Nat} {price : Nat → Nat}

theorem reduced (price : Nat → Nat) (a : Graph) (w cap i : Nat) :
    (edges price a w cap i).length ≤ (admitted a cap i).length := by
  rw [edges,baseline,List.length_append,List.length_append,lengths,lengths,keep]
  exact Nat.add_le_add_left ((order ..).mass_prune _ _) _

theorem count (a : Graph) (cap i : Nat) :
    (allowed a cap i).length ≤ a.depth :=
  Nat.le_trans (List.length_filter_le ..) (a.count_limit i)

theorem probes (price : Nat → Nat) (a : Graph) (w cap i : Nat) :
    let spans := allowed a cap i
    (order price w cap).cost spans + spans.length ≤ a.depth*a.depth := by
  have bound := count a cap i
  exact Nat.le_trans ((order price w cap).work _) (Nat.mul_le_mul bound bound)

theorem generated (a : Graph) (cap i : Nat) :
    (admitted a cap i).length ≤ 1 + a.depth * a.limits.maxLength := by
  have first : (literals a i).length ≤ 1 := by
    rw [literals,List.length_map]
    cases a.input[i]? <;> simp
  rw [baseline,List.length_append]
  refine Nat.add_le_add first (Nat.le_trans (product Span.tokens (allowed a cap i) ?_)
    (Nat.mul_le_mul_right _ (count a cap i)))
  intro s mem
  have hit := (List.mem_filter.mp mem).1
  have edge : a.Allowed i (.copy s.distance s.hi) :=
    Graph.span_iff.mp ⟨s,hit,rfl,Ring.active hit,Nat.le_refl _⟩
  have lo := (edge_copy.mp edge.1).1.2.2.2
  have admitted : a.Allowed i (.copy s.distance s.lo) :=
    Graph.span_iff.mp ⟨s,hit,rfl,Nat.le_refl _,Ring.active hit⟩
  have low := (edge_copy.mp admitted.1).1.2.1
  change size s ≤ _
  rw [extent];omega

end RCompress.LZ.Wave.Joint.Spans
