import RCompress.Core.Numbering
import RCompress.Core.Bytes

namespace RCompress.Wire.Reserve

variable {α β : Type}

def Separate (word : α → Bytes) : Prop :=
  ∀ x y pre post, word x ++ pre = word y ++ post → x = y

def TwoLengths (w : Nat) (word : α → Bytes) :=
  ∀ x, (word x).length = w ∨ (word x).length = w+1

/-- One point per key, plus the other 255 last-byte choices for
    every known short key. -/
def complete (w : Nat) (word : α → Bytes) (sub : β → α) : α ⊕ (β × Fin 255) → Bytes
  | .inl x => word x ++ (if (word x).length = w then [0] else [])
  | .inr (y,i) => word (sub y) ++ [(i.val+1).toUInt8]

variable {word : α → Bytes} {sub : β → α} {w : Nat}

theorem length (len : TwoLengths w word) (short : ∀ y, (word (sub y)).length = w)
    (v : α ⊕ (β × Fin 255)) : (complete w word sub v).length = w+1 := by
  rcases v with x|⟨y,i⟩
  · simp only [complete,List.length_append]
    rcases len x with eq | eq <;> simp [eq]
  · simp [complete,short]

theorem unique (sep : Separate word) (short : ∀ y, (word (sub y)).length = w)
    (inj : ∀ y z, sub y = sub z → y = z)
    (u v : α ⊕ (β × Fin 255)) (eq : complete w word sub u = complete w word sub v) :
    u = v := by
  have different (x : α) (y : β) (i : Fin 255) :
      complete w word sub (.inl x) ≠ complete w word sub (.inr (y,i)) := by
    intro same
    have := sep x (sub y) _ _ (show word x ++ (if (word x).length = w then [0] else []) =
      word (sub y) ++ [(i.val+1).toUInt8] from same)
    subst x
    simp only [complete,short,↓reduceIte] at same
    have ne := congrArg UInt8.toNat (List.cons.inj (List.append_cancel_left same)).1
    simp only [UInt8.toNat_ofNat',UInt8.toNat_zero] at ne
    omega
  rcases u with x|⟨y,i⟩ <;> rcases v with z|⟨a,j⟩
  · exact congrArg Sum.inl (sep x z _ _ eq)
  · exact False.elim (different x a j eq)
  · exact False.elim (different z y i eq.symm)
  · have h := inj y a (sep (sub y) (sub a) _ _ eq)
    subst a
    simp [complete] at eq
    have e := congrArg UInt8.toNat eq
    simp only [UInt8.toNat_ofNat'] at e
    have ij : i = j := Fin.ext (by omega)
    rw [ij]

theorem capacity (all : Numbering α) (subset : Numbering β) (sep : Separate word)
    (len : TwoLengths w word) (short : ∀ y, (word (sub y)).length = w)
    (inj : ∀ y z, sub y = sub z → y = z) :
    all.count + 255*subset.count ≤ 2^(8*(w+1)) := by
  let points := all.choice (subset.pair (Numbering.numbers 255 (by decide)))
  let id := fun v => value (unpack (complete w word sub v))
  have field v : LEField (w+1) (id v) (complete w word sub v) := ⟨length len short _,rfl⟩
  apply points.minimum id _ _
  · intro v
    exact (leField_iff.mp (field v)).1
  · intro x y same
    apply unique sep short inj
    rw [(leField_iff.mp (field x)).2,(leField_iff.mp (field y)).2,same]

end RCompress.Wire.Reserve
