import RCompress.Core.ByteObservation

namespace RCompress.Wire.Observation

def Within {α : Type} (good : Bytes → Prop) (f : Bytes → α) (a : Bytes) (sites : List Nat) :=
  ∀ b, b.length = a.length → good b → Agree sites a b → f b = f a

/-- Compute small slices of a large test vector without unfolding
    the construction of every byte during kernel evaluation. -/
structure Witness where
  size : Nat
  atByte : Nat → UInt8

namespace Witness

def bytes (x : Witness) : Bytes := (List.range x.size).map x.atByte

def sample (x : Witness) (i len : Nat) : Bytes :=
  (List.range' i (min len (x.size-i))).map x.atByte

@[simp] theorem length (x : Witness) : x.bytes.length = x.size := by simp [bytes]

theorem at_index (x : Witness) {i : Nat} (ok : i < x.size) :
    x.bytes[i]? = some (x.atByte i) := by
  rw [bytes,List.getElem?_map,List.getElem?_range ok];rfl

theorem slice (x : Witness) (i len : Nat) :
    x.sample i len = (x.bytes.drop i).take len := by
  apply List.ext_getElem?
  intro j
  by_cases lt : j < min len (x.size-i)
  · rw [sample,List.getElem?_map,List.getElem?_range' lt,Nat.one_mul,List.getElem?_take,
      ite_eq_left (by omega : j < len),List.getElem?_drop,at_index x (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simp [sample];omega),
      List.getElem?_eq_none (by simp;omega)]

def edit (x : Witness) (i : Nat) (b : UInt8) :=
  {x with atByte := fun j => if i = j then b else x.atByte j}

theorem avoid {x : Witness} {i : Nat} {b : UInt8} {s : List Nat} (no : i ∉ s) :
    Agree s x.bytes (x.edit i b).bytes := by
  intro j hit
  have neq : i ≠ j := by intro eq;subst j;contradiction
  by_cases lt : j < x.size
  · rw [at_index x lt,at_index (x.edit i b) lt]
    simp [edit,neq]
  · rw [List.getElem?_eq_none (by rw [length];omega),
      List.getElem?_eq_none (by rw [length];exact Nat.le_of_not_gt lt)]

theorem necessary {α : Type} {good : Bytes → Prop} {f : Bytes → α} {x : Witness}
    {s : List Nat} (cert : Within good f x.bytes s) {i : Nat} {b : UInt8}
    (ok : good (x.edit i b).bytes) (different : f (x.edit i b).bytes ≠ f x.bytes) : i ∈ s := by
  apply Classical.byContradiction
  intro miss
  exact different (cert _ (by rw [length,length];rfl) ok (avoid miss))

end Witness
end RCompress.Wire.Observation
