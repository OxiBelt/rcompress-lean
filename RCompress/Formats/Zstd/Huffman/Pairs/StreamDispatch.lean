import RCompress.Formats.Zstd.Huffman.Pairs.FourCertificate

import RCompress.Formats.Zstd.Literals

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def identify (b : Book) : Option Origin :=
  let i := b.widths.length-16
  if hi : i < 241 then
    let a : Origin := ⟨i,hi⟩
    if b.depth = 4 ∧ b.widths = widths a then some a else none
  else none

theorem identify_iff {b : Book} {a : Origin} :
    identify b = some a ↔ b = book a := by
  constructor
  · intro hit
    rw [identify] at hit
    dsimp only at hit
    split at hit
    next inside =>
      split at hit
      next eq =>
        cases hit
        obtain ⟨ws,d,h⟩ := b
        obtain ⟨dep,all⟩ := eq
        change d = 4 at dep
        subst d
        exact by
          unfold book
          congr 1
      next => contradiction
    next => contradiction
  · rintro rfl
    have n : (book a).widths.length-16 = a.val := by simp [book,widths]
    simp only [identify,n,dite_eq_left a.isLt]
    exact ite_eq_left ⟨rfl,rfl⟩

/-- Compute the origin once, retaining the fallback closure for any
    other book. The decoder argument order permits reuse of this step. -/
def compile (b : Book) : Literals.Header → Bytes → Option Bytes :=
  match identify b with
  | some a => fun h => if h.four then decodeFour a h.size else read a h.size
  | none => fun h => Literals.streams h b

def validator (b : Book) : Literals.Header → Array UInt8 → Bool :=
  match identify b with
  | some _ => fun h => if h.four then probeFour h.size else checkArray h.size
  | none => fun h xs => (Literals.streams h b xs.toList).isSome

theorem compile_eq (b : Book) (h : Literals.Header) (xs : Bytes) :
    compile b h xs = Literals.streams h b xs := by
  unfold compile
  cases e : identify b with
  | none => rfl
  | some a =>
    rw [identify_iff.mp e]
    simp only [Literals.streams]
    split
    · exact decodeFour_eq ..
    · exact exactRead ..

theorem validator_eq (b : Book) (h : Literals.Header) (raw : Array UInt8) :
    validator b h raw = (Literals.streams h b raw.toList).isSome := by
  unfold validator
  cases e : identify b with
  | none => rfl
  | some a =>
    rw [identify_iff.mp e]
    simp only [Literals.streams]
    split
    · exact (validate ..).symm
    · exact (probe ..).symm

end RCompress.Zstd.Huffman.Pairs
