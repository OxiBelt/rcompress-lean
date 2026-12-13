import RCompress.Core.Pocket
import RCompress.Core.Promotion
import RCompress.Formats.Zstd.SkipCount

namespace RCompress.Zstd.Incremental
open Wire

abbrev Octets := Scanner.Pocket 8

def number (n : Nat) : Scanner Octets Nat :=
  if h : n ≤ 8 then
    (Scanner.pocket n h).filterMap (fun xs => some (value (unpack xs)))
  else Scanner.stop none

theorem number_eq {n : Nat} (ok : n ≤ 8) : (number n).read = readLittle n := by
  funext xs
  rw [number,dite_eq_left ok,Scanner.filter_eq,Scanner.pocket_eq,readLittle]
  cases cut n xs with
  | none => rfl
  | some pair => cases pair;rfl

abbrev Last := Scanner.Both Octets Nat Octets
abbrev Fields := Scanner.Both Octets Nat Last
abbrev AfterMagic := Scanner.Both Octets Nat Fields

def fields (d : Descriptor) : Scanner Fields Header :=
  (number d.windowBytes).bind fun wd =>
  (number d.dictBytes).bind fun dict =>
  (number d.sizeBytes).filterMap fun n => some (RawHeader.mk d wd dict n).meaning

def afterMagic : Scanner AfterMagic Header :=
  (number 1).bind fun flags =>
    match Descriptor.read flags with
    | none => Scanner.stop none
    | some d => fields d

theorem fields_eq (d : Descriptor) (xs : Bytes) : (fields d).read xs = (do
    let (wd,r) ← readLittle d.windowBytes xs
    let (dict,r) ← readLittle d.dictBytes r
    let (size,r) ← readLittle d.sizeBytes r
    some ((RawHeader.mk d wd dict size).meaning,r)) := by
  have a : d.windowBytes ≤ 8 := by unfold Descriptor.windowBytes;split <;> decide
  have b : d.dictBytes ≤ 8 := by unfold Descriptor.dictBytes;split <;> decide
  have c : d.sizeBytes ≤ 8 := by
    unfold Descriptor.sizeBytes
    split <;> first | decide | (split <;> decide)
  simp only [fields,Scanner.read_bind,Scanner.filter_eq,number_eq a,number_eq b,
    number_eq c,Option.map_some,Option.bind_eq_bind]

theorem tail_eq (xs : Bytes) : afterMagic.read xs = (do
    let (f,r) ← readLittle 1 xs
    let d ← Descriptor.read f
    let (wd,r) ← readLittle d.windowBytes r
    let (dict,r) ← readLittle d.dictBytes r
    let (size,r) ← readLittle d.sizeBytes r
    some ((RawHeader.mk d wd dict size).meaning,r)) := by
  rw [afterMagic,Scanner.read_bind,number_eq (by decide)]
  cases readLittle 1 xs with
  | none => rfl
  | some pair =>
    obtain ⟨v,r⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases Descriptor.read v with
    | none => rw [Scanner.read_stop];rfl
    | some d => exact fields_eq d _

def marker := 0xfd2fb528

theorem word_four {bs : Bytes} (len : bs.length = 4) :
    value (unpack bs) = marker ↔ bs = magic := by
  constructor
  · intro eq
    have code : LEField 4 marker bs := ⟨len,eq⟩
    exact (leField_iff.mp code).2.trans (by decide +kernel)
  · rintro rfl;decide +kernel

theorem header (xs : Bytes) : readHeader xs =
    ((readLittle 4 xs).bind (fun (n,r) => if n = marker then afterMagic.read r else none)) := by
  rw [readHeader,readLittle]
  cases tag : cut 4 xs with
  | none => rfl
  | some pair =>
    obtain ⟨b,r⟩ := pair
    have eq := word_four (cut_iff.mp tag).1
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,eq,tail_eq]
    split <;> simp_all

end RCompress.Zstd.Incremental
