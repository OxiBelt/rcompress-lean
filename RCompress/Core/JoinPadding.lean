import RCompress.Core.FirstPad

namespace RCompress.Wire.FirstPad

def connect (a : Option Nat) (n : Nat) (b : Option Nat) :=
  match a with
  | some k => some k
  | none => shift n b

variable {a b : Bits} {p n : Nat} {c d : Option Nat}

theorem prepend (prior : Bits) (ok : Fits (p+prior.length) a c) :
    Fits p (prior++a) (shift prior.length c) := by
  cases c with
  | none => trivial
  | some i =>
    obtain ⟨pre,tail,rfl,rfl⟩ := ok
    exact ⟨prior++pre,tail,List.length_append,by simp [List.append_assoc,Nat.add_assoc]⟩

theorem fits_connect (first : Fits p a c) (second : Fits (p+a.length) b d) :
    Fits p (a++b) (connect c a.length d) := by
  cases c with
  | none => exact prepend a second
  | some i =>
    obtain ⟨pre,tail,rfl,rfl⟩ := first
    exact ⟨pre,tail++b,rfl,List.append_assoc ..⟩

theorem gap (p n : Nat) : (p+n+padding (p+n))%8 = 0 := by
  unfold padding;omega

theorem aligned_after (first : Fits p a (some n)) (q : Nat) :
    (p+a.length)%8 = (q+(adjust p q (some n) a).length)%8 := by
  obtain ⟨pre,tail,rfl,rfl⟩ := first
  rw [earlier]
  have l := gap p pre.length
  have r := gap q pre.length
  simp only [List.length_append,zeros,List.length_replicate]
  omega

theorem transport (first : Fits p a c) (second : Fits (p+a.length) b d) (q : Nat) :
    adjust p q (connect c a.length d) (a++b) =
      adjust p q c a ++ adjust (p+a.length) (q+(adjust p q c a).length) d b := by
  cases c with
  | none => exact behind p q a b d
  | some i =>
    rw [same second (aligned_after first q)]
    obtain ⟨pre,tail,rfl,rfl⟩ := first
    rw [connect,List.append_assoc,earlier,earlier]
    simp only [List.append_assoc]

end RCompress.Wire.FirstPad
