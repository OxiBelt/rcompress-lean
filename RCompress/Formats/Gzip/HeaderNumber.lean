import RCompress.Core.ShelfNumber
import RCompress.Formats.Gzip.CompactHeader

namespace RCompress.Gzip.Skip
open Wire

def stampCode : Numbering Stamp := (Numbering.word 32).optional

def infoCode : Numbering Info :=
  (Numbering.byte.pair stampCode).transform (fun v => ⟨v.1,v.2⟩) (fun v => (v.flags,v.crc))
    (fun _ => rfl) (fun _ => rfl)

def short := Scanner.numbered 1
def extraSize := Numbering.numbers 65536 (by decide)
def remainingCount := Numbering.numbers 65535 (by decide)

def nested :=
  let extras := short.choice (extraSize.pair (remainingCount.pair stampCode))
  let strings := stampCode.choice (stampCode.pair stampCode)
  let data := extras.choice (stampCode.pair strings)
  let a := (Scanner.numbered 9).choice (infoCode.pair data)
  a.choice (stampCode.pair short)

def numbered :=
  let a := (Scanner.numbered 3).choice ((Numbering.numbers 6 (by decide)).pair infoCode)
  let extras := (infoCode.pair short).choice (remainingCount.pair infoCode)
  let data := (extras.choice infoCode).choice infoCode
  (a.choice data).choice (infoCode.pair short)

theorem counts :
    nested.count = 87112286053454394840210873757116030649602 ∧
    numbered.count = 72630439629752833 := by decide +kernel

theorem nested_width : 2^136 < nested.count ∧ nested.count ≤ 2^137 := by decide +kernel
theorem width : 2^56 < numbered.count ∧ numbered.count ≤ 2^57 := by decide +kernel

theorem required {α : Type} (c : Numbering α) {n : Nat} (large : 2^n < c.count)
    (encode : α → Nat) (injective : ∀ a b, encode a = encode b → a = b) :
    ∃ s, 2^n ≤ encode s := by
  apply Classical.byContradiction
  intro no
  have small : ∀ a, encode a < 2^n := fun a => Nat.lt_of_not_ge (fun le => no ⟨a,le⟩)
  exact Nat.not_lt_of_ge (c.minimum encode injective _ small) large

def checkpoint := Scanner.freeze numbered Compact.scanner.start

def consume := Compact.scanner.packed numbered

theorem read_compact (xs : Bytes) :
    Scanner.finish (consume checkpoint xs) = (readHeader xs).map (fun v => ((),v.2)) := by
  rw [← same,← Compact.equivalent,consume,checkpoint,Scanner.packed_eq,Scanner.read,Scanner.fromState]
  cases Compact.scanner.feed Compact.scanner.start xs with
  | mk state tail => cases state <;> rfl

theorem nested_read (xs : Bytes) :
    Scanner.finish (scanner.packed nested (Scanner.freeze nested scanner.start) xs) =
      (readHeader xs).map (fun v => ((),v.2)) := by
  rw [← same,Scanner.packed_eq,Scanner.read,Scanner.fromState]
  cases scanner.feed scanner.start xs with
  | mk state tail => cases state <;> rfl

theorem resume (state : Gate Nat Unit) (xs ys : Bytes) :
    consume state (xs++ys) =
      let (next,rest) := consume state xs
      consume next (rest++ys) := Scanner.packed_add ..

end RCompress.Gzip.Skip
