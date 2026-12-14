import RCompress.Core.ByteEscape
import RCompress.Prefix.ActiveLimit

namespace RCompress.PrefixCode.Threshold.Mixed
open Wire Enumerate

def short := 4141460322
def sparse := 4091348697

variable {word : Signature → Bytes} {α : Type}

theorem upper (len : Reserve.TwoLengths 4 word) (sep : Reserve.Separate word)
    (part : Numbering α) (inc : α → Signature) (inj : ∀ x y, inc x = inc y → x = y)
    (tiny : ∀ x, (word (inc x)).length = 4) :
    part.count ≤ short := by
  have bound := Reserve.capacity numbering part sep len tiny inj
  change classes + 255*part.count ≤ 2^(8*4+8) at bound
  unfold classes at bound
  unfold short
  omega

def inject (xs : Signatures 136) : Signature :=
  ⟨xs.val,xs.property.1,xs.property.2.1,Nat.le_trans xs.property.2.2 (by decide)⟩

theorem impossible (len : Reserve.TwoLengths 4 word) (sep : Reserve.Separate word) :
    ¬ ∀ x, (word (inject x)).length = 4 := by
  intro tiny
  have h := upper len sep (numbers 136 4227706737 (by decide) neighbors.2.1)
    inject (fun _ _ eq => Subtype.ext (congrArg (fun q : Signature => q.val) eq)) tiny
  change 4227706737 ≤ short at h
  unfold short at h
  omega

def maximal (x : Signature) := Reserve.emit 4 short (numbering.rank x)

theorem full_space : short ≤ 2^(8*4) ∧ classes ≤ Reserve.room 4 short := by decide

theorem exact : Reserve.TwoLengths 4 maximal ∧ Reserve.Separate maximal ∧
    ∃ inc : Fin short → Signature, (∀ i j, inc i = inc j → i = j) ∧
      ∀ i, (maximal (inc i)).length = 4 := by
  have back (x : Signature) (tail : Bytes) :
      Reserve.read 4 short (maximal x ++ tail) = some (numbering.rank x,tail) :=
    Reserve.recover full_space.1 (Nat.lt_of_lt_of_le (numbering.bound x) full_space.2) _
  have room (i : Fin short) : i.val < numbering.count :=
    Nat.lt_of_lt_of_le i.isLt (by decide +kernel)
  refine ⟨?_,?_,fun i => numbering.unrank i.val,?_,?_⟩
  · intro x
    rw [maximal,Reserve.lengths]
    split <;> simp
  · intro x y a b eq
    have test := back x a
    rw [eq,back] at test
    have rankEq := (Prod.mk.inj (Option.some.inj test)).1
    exact (numbering.decode x).symm.trans
      ((congrArg numbering.unrank rankEq.symm).trans (numbering.decode y))
  · intro i j eq
    have h := congrArg numbering.rank eq
    rw [numbering.encode _ (room i),numbering.encode _ (room j)] at h
    exact Fin.ext h
  · intro i
    rw [maximal,Reserve.lengths,numbering.encode _ (room i),ite_eq_left i.isLt]

end RCompress.PrefixCode.Threshold.Mixed
