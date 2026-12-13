import RCompress.Algorithms.Credit.SpanSummary

namespace RCompress.LZ.Credit

def Inside (lo hi : Nat) : Token → Prop
  | .lit _ => True
  | .copy d n => 0 < d ∧ 0 < n ∧ lo ≤ n ∧ n ≤ hi

def Fits (p : Limits) (base : Nat) (ts : List Token) :=
  (∀ t ∈ ts, Inside p.minLength p.maxLength t) ∧
  (bill ts).seed ≤ base ∧ (bill ts).reach ≤ p.window

variable {p : Limits} {h x : Bytes} {ts : List Token} {t : Token}

theorem legal :
    (∃ x, Step p h t x) ↔ Inside p.minLength p.maxLength t ∧
    (single t).seed ≤ h.length ∧ (single t).reach ≤ p.window := by
  cases t with
  | lit b => exact ⟨fun _ => ⟨trivial,Nat.zero_le _,Nat.zero_le _⟩,fun _ => ⟨[b],rfl⟩⟩
  | copy d n =>
    constructor
    · rintro ⟨_,⟨win,size⟩,_,pos,low,_⟩
      exact ⟨⟨pos,size⟩,low,win⟩
    · rintro ⟨⟨pos,size⟩,low,win⟩
      exact ⟨scalar h d n,⟨win,size⟩,scalar_length ..,scalar_spec pos low⟩

theorem next :
    Fits p h.length (t::ts) ↔ (∃ x, Step p h t x) ∧ Fits p (h.length+t.size) ts := by
  rw [legal,Fits,Fits,cons,List.forall_mem_cons,thenDo]
  simp only [size]
  grind

theorem possible :
    (∃ x, Expands p h ts x) ↔ Fits p h.length ts := by
  induction ts generalizing h with
  | nil => simp [Fits,bill,empty]
  | cons t ts ih =>
    rw [next]
    constructor
    · rintro ⟨_,path⟩
      cases path with
      | cons step later =>
        have more := ih.mp ⟨_,later⟩
        rw [List.length_append,step.size] at more
        exact ⟨⟨_,step⟩,more⟩
    · rintro ⟨⟨x,step⟩,ok⟩
      rw [← step.size,← List.length_append,← ih] at ok
      obtain ⟨_,more⟩ := ok
      exact ⟨_,.cons step more⟩

theorem count (ok : Expands p h ts x) : (bill ts).size = x.length := by
  induction ok with
  | nil => rfl
  | cons step _ ih => rw [cons,thenDo,List.length_append,step.size];simp only [ih,size]

theorem admitted (k : Nat) :
    (∃ x, Expands p h ts x ∧ x.length ≤ k) ↔ Fits p h.length ts ∧ (bill ts).size ≤ k := by
  constructor
  · rintro ⟨x,valid,le⟩
    exact ⟨possible.mp ⟨_,valid⟩,by rwa [count valid]⟩
  · rintro ⟨fits,le⟩
    obtain ⟨_,valid⟩ := possible.mpr fits
    exact ⟨_,valid,by rwa [← count valid]⟩

end RCompress.LZ.Credit
