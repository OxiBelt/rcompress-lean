import RCompress.Algorithms.Checkpoint.CheckpointWord
import RCompress.Core.Numbering

namespace RCompress.LZ.Checkpoint
open Credit

variable {p : Limits} {h x : Bytes} {ts : List Token} {n r : Nat}

theorem anySource (ok : Expands p h ts x) {g : Bytes} (len : g.length = h.length) :
    ∃ y, Expands p g ts y :=
  possible.mpr (by rw [len];exact possible.mp ⟨_,ok⟩)

theorem refine (ok : Expands p h ts x) {g : Bytes} (len : g.length = h.length) (r : Nat) :
    observe p r h ts = observe p r g ts → code h.length r ts h = code h.length r ts g := by
  have enough := (possible.mp ⟨_,ok⟩).2.1
  have s : span h.length r ts ≤ g.length := by unfold span;omega
  have eq := classified ok r s (by rw [len];rfl)
  intro same
  rw [code,code,eq.mpr same]

theorem minimum (ok : Expands p h ts x) (r : Nat) (save : Bytes → Nat) (capacity : Nat)
    (fits : ∀ a : Bytes, a.length = h.length → save a < capacity)
    (faithful : ∀ a b : Bytes, a.length = h.length → b.length = h.length →
      save a = save b → observe p r a ts = observe p r b ts) :
    2^bits h.length r ts ≤ capacity := by
  let m := bits h.length r ts
  let rep := fun i : BitVec m => representative h.length r ts i.toNat
  have len (i : BitVec m) : (rep i).length = h.length := sizeRep ..
  have enough := (possible.mp ⟨_,ok⟩).2.1
  apply (Numbering.word m).minimum (fun i => save (rep i)) _ capacity (fun i => fits _ (len i))
  intro i j equal
  have obs := faithful _ _ (len i) (len j) equal
  obtain ⟨y,valid⟩ := anySource ok (len i)
  have eq := refine valid ((len j).trans (len i).symm) r obs
  rw [len i] at eq
  have codeRep (a : BitVec m) : code h.length r ts (rep a) = a.toNat :=
    valueRep enough a.isLt
  rw [codeRep i,codeRep j] at eq
  exact BitVec.eq_of_toNat_eq eq

theorem achieved (ok : Expands p h ts x) (r : Nat) :
    let n := h.length
    ∀ a : Bytes, a.length = n →
      code n r ts a < 2^bits n r ts ∧
      observe p r (expandCode n r ts (code n r ts a)) ts = observe p r a ts := by
  intro n a len
  obtain ⟨y,run⟩ := anySource ok len
  refine ⟨codeSpace ..,?_⟩
  rw [← len,decodeCode run,observe,decode_iff.mpr run];rfl

end RCompress.LZ.Checkpoint
