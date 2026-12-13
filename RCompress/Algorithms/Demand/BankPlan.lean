import RCompress.Algorithms.Demand.BankFold

namespace RCompress.LZ.Demand.Bank

variable {α σ : Type} {f : Bytes → α} {op : Updates α} {mode : Restore α}
    {bank : Bank α σ} {h x y : Bytes} {p : Limits} {t : Token}
    {roots : Set} {s : Script} {c : σ} {ts : List Token}

/-- The pending positions at any token boundary are within the
    permitted prefix window if the final requests are. -/
def Within (p : Limits) (n : Nat) (w : Set) :=
  ∀ i ∈ w, n-p.window ≤ i ∧ i ≤ n

theorem required (valid : Expands p h ts x) (target : Within p (h.length+x.length) roots)
    (cap : Nat) : Within p h.length (solve cap h.length ts roots).need := by
  have plan := exact valid cap (fun i mem => (target i mem).2)
  intro i mem
  have lower := plan.minimal _ (fun i hit => by
    have a := target i hit
    exact ⟨show h.length-p.window ≤ i by omega,a.2⟩)
      (interval valid (Nat.le_refl _) (Nat.le_refl _) cap) i (.inl mem)
  exact ⟨lower.1,plan.shape.lo _ mem⟩

theorem next (rule : Preserves op f) (ok : mode.Valid f) (step : Step p h t x)
    (span : p.window+max 1 p.maxLength ≤ bank.retain)
    (target : Within p (h.length+x.length) s.need)
    (ready : bank.Agrees f h (advance mode.width h.length t s).need c) :
    bank.Agrees f (h++x) s.need
      (bank.exec mode op ((carve h.length s.need).2.map (atPos h.length t)) c) := by
  intro j mem
  obtain ⟨lo,hi⟩ := target j mem
  refine update rule ok step span ?_ ?_ (by omega) hi ?_
  · intro i m
    obtain ⟨hit,gt⟩ := (partition _ _ _).2.mp m
    exact ⟨gt,(target _ hit).2⟩
  · intro i m j src
    obtain ⟨hit,gt⟩ := (partition _ _ _).2.mp m
    exact ready j (grows.mpr (.inr ⟨i,hit,gt,src⟩))
  · by_cases lt : h.length < j
    · exact .inl ((partition _ _ _).2.mpr ⟨mem,lt⟩)
    · have past := Nat.le_of_not_gt lt
      right
      rw [List.take_append_of_le_length past]
      exact ready j (grows.mpr (.inl ⟨mem,past⟩))

theorem verifies (rule : Preserves op f) (ok : mode.Valid f) (valid : Expands p h ts x)
    (span : p.window+max 1 p.maxLength ≤ bank.retain)
    (target : Within p (h.length+x.length) roots)
    (ready : bank.Agrees f h (solve mode.width h.length ts roots).need c) :
    bank.Agrees f (h++x) roots
      (bank.exec mode op (solve mode.width h.length ts roots).plan c) := by
  induction valid generalizing c with
  | nil => rw [List.append_nil];exact ready
  | @cons h t ts x y step rest ih =>
    rw [List.length_append,← Nat.add_assoc,← List.length_append] at target
    have localNeed := required rest target mode.width
    rw [cons,← step.size,← List.length_append] at ready ⊢
    have emitted := next rule ok step span (by rw [← List.length_append];exact localNeed) ready
    simp only [advance,← List.append_assoc,split]
    exact ih target emitted

end RCompress.LZ.Demand.Bank
