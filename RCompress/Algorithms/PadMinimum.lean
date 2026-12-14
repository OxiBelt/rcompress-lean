import RCompress.Algorithms.PadCover

namespace RCompress.Deflate.Splice.Pad
open Wire Align

variable {p cap : Nat} {h : Bits} {m : Method} {xs : List Piece}

theorem valid (pos : h.length = padding p) (chosen : pick p cap h = some m) :
    Fits p cap h (code p h m) := sound pos (List.minOn?_mem chosen)

theorem optimal (pos : h.length = padding p) (chosen : pick p cap h = some m)
    (other : Fits p cap h xs) :
    (encode p (code p h m)).length ≤ (encode p xs).length := by
  obtain ⟨a,admit,better⟩ := cover pos other
  rw [pick,List.minOn?_eq_some_minOn (List.ne_nil_of_mem admit)] at chosen
  cases chosen
  rw [size]
  exact Nat.le_trans (List.apply_minOn_le_of_mem admit) better

theorem possible (pos : h.length = padding p) :
    (∃ m, pick p cap h = some m) ↔ ∃ xs, Fits p cap h xs := by
  constructor
  · rintro ⟨_,hit⟩
    exact ⟨_,valid pos hit⟩
  · rintro ⟨_,ok⟩
    obtain ⟨_,mem,_⟩ := cover pos ok
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem)⟩

theorem prices (p : Nat) : charge p = charge (p%8) := by
  funext m
  cases m with
  | plain => rfl
  | raw | tree => simp only [charge,padding];omega
  | fixed a =>
    cases a <;> simp only [charge,pieces,Align.fixedPrice,rawPrice,empty,ticks,padding] <;> omega

theorem sameList (p cap : Nat) :
    options p cap = options (p%8) (min cap 3) := by
  by_cases aligned : p%8 = 0
  · simp [options,aligned]
  by_cases zero : cap = 0
  · simp [options,aligned,zero]
  have eq : Align.select (p+10) (cap-1) = Align.select (p%8+10) (min cap 3-1) := by
    have phase : (p+10)%8 = (p%8+10)%8 := by omega
    have tight : cap-1 = 0 ↔ min cap 3 - 1 = 0 := by omega
    have budget : (p+10)%2 = 0 ∧ ticks (p+10) ≤ cap-1 ↔
        (p%8+10)%2 = 0 ∧ ticks (p%8+10) ≤ min cap 3 - 1 := by
      unfold ticks padding;omega
    simp only [Align.select,phase,tight,budget]
  simp only [options,Nat.mod_mod,aligned,zero,show min cap 3 ≠ 0 by omega,
    ↓reduceIte,eq]

theorem canonical (p cap : Nat) (h : Bits) :
    pick p cap h = pick (p%8) (min cap 3) h := by
  rw [pick,pick,candidates,sameList,prices];rfl

end RCompress.Deflate.Splice.Pad
