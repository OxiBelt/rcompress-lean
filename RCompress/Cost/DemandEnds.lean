import RCompress.Cost.DemandBounds

namespace RCompress.LZ.Demand

def ends : Nat → List Token → List Nat
  | _, [] => []
  | b,t::ts => (b+t.size)::ends (b+t.size) ts

variable {p : Limits} {h out : Bytes} {ts : List Token} {cap : Nat}
    {g : Nat → Prop} {roots : Set} {s : Script}

theorem ends_size (b : Nat) (ts : List Token) : (ends b ts).length = ts.length := by
  induction ts generalizing b <;> simp [ends, *]

theorem ends_rise (ok : Expands p h ts out) :
    (ends h.length ts).Nodup ∧ ∀ i ∈ ends h.length ts, h.length < i := by
  induction ok with
  | nil => simp [ends]
  | @cons h t ts x y step later ih =>
    have pos := step.positive
    rw [List.length_append,step.size] at ih
    rw [step.size] at pos
    rw [ends,List.nodup_cons]
    refine ⟨⟨fun mem => Nat.lt_irrefl _ (ih.2 _ mem),ih.1⟩,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl|mem
    · omega
    · have := ih.2 _ mem;omega

theorem baseInput (b : Nat) (t : Token) (i cap : Nat) : b ∈ (atPos b t i).needs cap := by
  cases t with
  | lit => simp [atPos,Query.needs]
  | copy d _ => by_cases e : (i-b)%d = 0 ∨ d ≤ cap <;> simp only [atPos,Query.needs,e,↓reduceIte] <;> simp

theorem Closed.endsIn (ok : Closed cap g h.length ts) (valid : Expands p h ts out)
    (goal : g (h.length+out.length)) :
    g h.length ∧ ∀ i ∈ ends h.length ts, g i := by
  induction valid with
  | nil => exact ⟨goal,by simp [ends]⟩
  | @cons h t ts x y step rest ih =>
    rw [Closed] at ok
    rw [List.length_append,step.size,← Nat.add_assoc] at goal
    have h1 := step.positive
    rw [step.size] at h1
    rw [List.length_append,step.size] at ih
    obtain ⟨last,other⟩ := ih ok.2 goal
    exact ⟨ok.1 _ (by omega) (Nat.le_refl _) last _ (baseInput ..),
      by rw [ends];exact List.forall_mem_cons.mpr ⟨last,other⟩⟩

theorem floor (valid : Expands p h ts out) (ok : Least cap h.length ts roots s)
    (goal : h.length+out.length ∈ roots) :
    h.length ∈ s.need ∧ ts.length ≤ s.plan.length := by
  have h1 := ok.closure.endsIn valid (ok.covers _ goal)
  have rising := ends_rise valid
  have sub : ends h.length ts ⊆ s.writes := by
    intro i mem
    exact (h1.2 i mem).resolve_left (fun h => Nat.not_le_of_gt (rising.2 _ mem) (ok.shape.lo i h))
  refine ⟨h1.1.resolve_right (fun h => Nat.lt_irrefl _ (ok.shape.hi _ h)),?_⟩
  simpa only [ends_size,Script.writes,List.length_map] using rising.1.length_le_of_subset sub

end RCompress.LZ.Demand
