import RCompress.Algorithms.Credit.SpanTouch

namespace RCompress.LZ.Credit

variable {p q : Limits} {h g x y : Bytes} {t : Token} {ts : List Token}

theorem equalStep (a : Step p h t x) (b : Step q g t y) :
    x = y ↔ Agree (Reads t) h g := by
  cases t with
  | lit v =>
    have one : x = [v] := a
    have two : y = [v] := b
    simp [one,two,Agree,Reads]
  | copy d n =>
    have e := equalCopy a.2.2 b.2.2 (a.2.1.trans b.2.1.symm)
    rwa [show x.length = n from a.2.1] at e

theorem shift (need : Nat → Prop) (h g x : Bytes) :
    Agree need (h++x) (g++x) ↔ Agree (fun j => need (j+x.length)) h g := by
  constructor
  · intro ok i mem
    have hit := ok (i+x.length) mem
    rwa [List.reverse_append,List.reverse_append,
      List.getElem?_append_right (by simp),
      List.getElem?_append_right (by simp),List.length_reverse,Nat.add_sub_cancel] at hit
  · intro ok i mem
    rw [List.reverse_append,List.reverse_append]
    by_cases lt : i < x.reverse.length
    · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
    · have le := Nat.le_of_not_gt lt
      rw [List.getElem?_append_right le,List.getElem?_append_right le]
      rw [List.length_reverse] at le ⊢
      exact ok _ (by simpa only [Nat.sub_add_cancel le])

theorem chain (t : Token) (ts : List Token) (h g : Bytes) :
    Agree (Touches (t::ts)) h g ↔ Agree (Reads t) h g ∧
      Agree (fun j => Touches ts (j+t.size)) h g := by
  simp only [Agree,Touches]
  grind

/-- Exact dependence, permitting histories of different lengths and
    distinct legal policies. Each directly accessed byte is observable. -/
theorem iff_same (first : Expands p h ts x) (second : Expands q g ts y) :
    x = y ↔ Agree (Touches ts) h g := by
  induction first generalizing g y with
  | nil =>
    have eq := expands_nil.mp second
    simp [eq,Agree,Touches]
  | @cons h t ts a b this later ih =>
    obtain ⟨c,d,that,rest,rfl⟩ := expands_cons.mp second
    rw [chain]
    constructor
    · intro eq
      obtain ⟨rfl,rfl⟩ := List.append_inj eq (this.size.trans that.size.symm)
      refine ⟨(equalStep this that).mp rfl,?_⟩
      rw [← this.size,← shift]
      exact (ih rest).mp rfl
    · rintro ⟨left,right⟩
      obtain rfl := (equalStep this that).mpr left
      rw [← this.size,← shift] at right
      exact congrArg (a++·) ((ih rest).mpr right)

theorem same_iff (first : Expands p h ts x) (g : Bytes) :
    Expands p g ts x ↔ (bill ts).seed ≤ g.length ∧ Agree (Touches ts) h g := by
  constructor
  · intro second
    exact ⟨(possible.mp ⟨_,second⟩).2.1,(iff_same first second).mp rfl⟩
  · rintro ⟨room,equal⟩
    obtain ⟨ok,_,window⟩ := possible.mp ⟨_,first⟩
    obtain ⟨y,valid⟩ := (possible (p := p) (ts := ts) (h := g)).mpr ⟨ok,room,window⟩
    rwa [(iff_same first valid).mpr equal]

end RCompress.LZ.Credit
