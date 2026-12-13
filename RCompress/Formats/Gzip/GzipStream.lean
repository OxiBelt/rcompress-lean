import RCompress.Formats.Integrity
import RCompress.Formats.Gzip.HeaderCheckpoint

namespace RCompress.Gzip.Incremental
open Envelope Wire

def wrapper : Wrapper Skip.Compact.State Unit SumSize where
  header := Skip.Compact.scanner
  params _ := {}
  history _ := []
  integrity := crc

abbrev State := Port Skip.Compact.State Unit (Body SumSize)

def initial (k : Nat) : State := wrapper.machine.initial k
def feed (s : State) := wrapper.machine.feed s

variable {k n : Nat} {xs out tail : Bytes}

theorem stream_iff :
    wrapper.read k xs = some (out,n,tail) ↔
    n = k-out.length ∧ readMember k xs = some (out,tail) := by
  rw [Wrapper.exact,member_iff]
  simp only [wrapper,crc_eq]
  constructor
  · rintro ⟨le,rfl,⟨⟩,rest,raw,seen,body,rfl⟩
    obtain ⟨h,valid,rfl⟩ := Skip.Compact.exact.mp seen
    have size : isize out < 2^(8*4) := Nat.mod_lt _ (by decide)
    refine ⟨rfl,le,_,.data (header_shape.mpr ⟨valid,rfl⟩) body
      (leField_iff.mpr ⟨CRC.bound _,rfl⟩) (leField_iff.mpr ⟨size,rfl⟩),?_⟩
    simp only [List.append_assoc]
  · rintro ⟨rfl,le,front,member,rfl⟩
    cases member with
    | @data h head payload sum size hdr body digest len =>
      obtain ⟨valid,rfl⟩ := header_shape.mp hdr
      obtain ⟨_,rfl⟩ := leField_iff.mp digest
      obtain ⟨_,rfl⟩ := leField_iff.mp len
      refine ⟨le,rfl,(),_,payload,?_,body,rfl⟩
      exact Skip.Compact.exact.mpr ⟨h,valid,by simp only [List.append_assoc]⟩

theorem result {chunks : List Bytes} :
    (wrapper.run k chunks).extract = some (out,n,tail) ↔
    n = k-out.length ∧ readMember k chunks.flatten = some (out,tail) := by
  rw [Wrapper.composed];exact stream_iff

theorem member :
    (feed (initial k) xs).extract = some (out,n,tail) ↔
    n = k-out.length ∧ readMember k xs = some (out,tail) :=
  stream_iff

theorem continuation {s t : State} (valid : wrapper.machine.valid s)
    (hit : feed s xs = .more out t) :
    wrapper.machine.valid t := wrapper.machine.keep valid hit

end RCompress.Gzip.Incremental
