import RCompress.Formats.Container.PeakReplay

namespace RCompress.Container.Stream.Pressure
open Wire

/-- Tight comparisons can depend on the reachable body and spelling
    maxima, not only on the declared cap. -/
structure Bounds (width size : Nat) (cs : List Located) : Prop where
  head : ∀ a ∈ cs, a.chunk.lengthField.length ≤ width
  body : ∀ a ∈ cs, a.chunk.payloadSize ≤ size

def Scale (width size a b c : Nat) :=
  c ≤ b ∧ b ≤ a ∧ a ≤ b+width ∧ b ≤ c+(size-1)

theorem ordered {width size : Nat} {cs : List Located} (ok : Bounds width size cs)
    (p : Profile) (z : LayoutState) :
    Scale width size (bill .pocket p z cs) (bill .fixed p z cs) (bill .stream p z cs) := by
  unfold Scale
  induction cs generalizing z with
  | nil => simp [bill]
  | cons a xs ih =>
    obtain ⟨widthOne,more⟩ := List.forall_mem_cons.mp ok.head
    obtain ⟨sizeOne,rest⟩ := List.forall_mem_cons.mp ok.body
    have tail := ih ⟨more,rest⟩ (z.step p a)
    have h := Buffered.normal a.chunk
    simp only [bill,Reader.pay]
    omega

theorem frame {xs : Bytes} {f : Frame} {cap : Nat} (bytes : f.WireWord xs)
    (safe : Admitted cap f.chunks) (p : Profile) :
    Scale 9 (min cap full) (frameBill .pocket p f) (frameBill .fixed p f)
      (frameBill .stream p f) := by
  refine ordered ⟨?_,?_⟩ _ _
  · intro a mem
    obtain ⟨_,_,_,word,_,_⟩ := bytes.spans mem
    exact word.1.2
  · intro a mem
    obtain ⟨_,_,_,word,_,_⟩ := bytes.spans mem
    have fits := (Debt.in_frame bytes safe mem).1
    have bound := word.bounds.1
    unfold full
    omega

theorem holds {p : Policy} {s : Brotli.Standard} {k cap : Nat} {parts : List Bytes}
    {out : Archive × Nat} (ok : Extraction.decode p s k cap parts = some out) :
    Scale 9 (min cap full) (old p s k cap parts.flatten) (charged false p s k cap parts.flatten)
      (cost p s k cap parts.flatten) := by
  obtain ⟨f,parse,safe,eq⟩ := all ok
  have h := frame (Frame.parse_iff.mp parse) safe p.profile
  rw [← eq,← eq,← eq] at h
  exact h

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure

/-- A particular incoming debt and actual chunk in the layout walk. -/
inductive Visit (p : Profile) : LayoutState → List Located → Nat → Chunk → Prop
  | first (z : LayoutState) (a : Located) (xs : List Located) :
      Visit p z (a::xs) z.pending.volume a.chunk
  | later {z : LayoutState} {a : Located} {xs : List Located} {m : Nat} {c : Chunk} :
      Visit p (z.step p a) xs m c → Visit p z (a::xs) m c

variable {p : Profile} {z : LayoutState} {cs : List Located} {m : Nat} {c : Chunk}

theorem Visit.bound (h : Visit p z cs m c) (r : Reader) :
    m + r.pay c ≤ bill r p z cs := by
  induction h with
  | first => rw [bill];exact Nat.le_max_left ..
  | later _ ih => rw [bill];exact Nat.le_trans ih (Nat.le_max_right ..)

theorem Visit.fits {w n : Nat} (h : Visit p z cs m c) (ok : Bounds w n cs) :
    c.lengthField.length ≤ w ∧ c.payloadSize ≤ n := by
  induction h with
  | first => exact ⟨ok.head _ (by simp),ok.body _ (by simp)⟩
  | later _ ih =>
    exact ih ⟨(List.forall_mem_cons.mp ok.head).2,(List.forall_mem_cons.mp ok.body).2⟩

theorem witness {r t : Reader} {b : Nat} (greater : b < bill r p z cs)
    (lower : bill t p z cs ≤ b) :
    ∃ x a, Visit p z cs x a ∧ x + r.pay a = bill r p z cs := by
  induction cs generalizing z with
  | nil => rw [bill] at greater lower;omega
  | cons a xs ih =>
    rw [bill] at greater lower ⊢
    by_cases big : z.pending.volume + r.pay a.chunk ≥ bill r p (z.step p a) xs
    · exact ⟨_,_,.first z a xs,(Nat.max_eq_left big).symm⟩
    · obtain ⟨x,c,h,eq⟩ := ih (z := z.step p a) (by omega) (by omega)
      exact ⟨x,c,.later h,by omega⟩

theorem simultaneous {w n : Nat} (ok : Bounds w n cs) (pos : 2 ≤ n) :
    bill .pocket p z cs = bill .stream p z cs + (n-1) + w ↔
      ∃ x a, Visit p z cs x a ∧ x = bill .stream p z cs ∧
        a.payloadSize = n ∧ a.lengthField.length = w ∧ extra a = 0 := by
  constructor
  · intro eq
    have gt : bill .stream p z cs < bill .pocket p z cs := by omega
    obtain ⟨x,a,h,hit⟩ := witness gt (Nat.le_refl _)
    obtain ⟨width,body⟩ := h.fits ok
    have lo := h.bound .stream
    refine ⟨x,a,h,?_⟩
    simp only [Reader.pay,Buffered.delta,Buffered.header,↓reduceIte] at hit lo
    split at hit <;> omega
  · rintro ⟨x,a,h,rfl,size,width,_⟩
    have le := h.bound .pocket
    have hi := ordered ok p z
    unfold Scale at hi
    simp only [Reader.pay,Buffered.delta,Buffered.header,size,width,↓reduceIte,
      ite_eq_right (by omega : ¬ n = 0)] at le
    omega

end RCompress.Container.Stream.Pressure
