import RCompress.Formats.Deflate.Body
import RCompress.Core.Packing
import RCompress.Reference.Greedy

namespace RCompress.Deflate
open Wire LZ

/-- One final fixed block in a byte container. Disregard only the unused
    high bits of the final byte, never a whole trailing byte. -/
def FixedStream (h out xs : Bytes) : Prop :=
  ∃ payload pad, Compressed fixedLL fixedD h out payload ∧
    pad.length < 8 ∧ unpack xs = [true, true, false] ++ payload ++ pad

def inflateFixed (h : Bytes) (limit : Nat) (xs : Bytes) : Option Bytes := do
  let (tag, bits) ← readLow 3 (unpack xs)
  if tag ≠ 3 then none else
    let (out, pad) ← readCompressed fixedLL fixedD h limit bits
    if pad.length < 8 then some out else none

def serializeFixed (ts : List Token) : Bytes :=
  pack (low 3 3 ++ body fixedLL fixedD ts)

variable {h out xs : Bytes} {k : Nat} {ts : List Token}

theorem inflateFixed_iff :
    inflateFixed h k xs = some out ↔ out.length ≤ k ∧ FixedStream h out xs := by
  constructor
  · intro e
    obtain ⟨⟨tag, bits⟩, read, next⟩ := Option.bind_eq_some_iff.mp e
    by_cases ht : tag ≠ 3
    · simp [ht] at next
    have : tag = 3 := by omega
    subst tag
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Prod.exists, compressed_iff] at next
    obtain ⟨o, pad, ⟨le, front, spec, rfl⟩, done⟩ := next
    split at done
    next short =>
      cases done
      exact ⟨le, front, pad, spec, short, by rw [List.append_assoc]; exact (readLow_iff.mp read).2⟩
    next => contradiction
  · rintro ⟨le, payload, pad, valid, short, eq⟩
    have r : readLow 3 (unpack xs) = some (3, payload ++ pad) := by
      rw [eq, List.append_assoc]
      exact readLow_emit (by decide : 3 < 2^3) _
    have dec : readCompressed fixedLL fixedD h k (payload ++ pad) = some (out,pad) :=
      compressed_iff.mpr ⟨le, payload, valid, rfl⟩
    simp [inflateFixed, r, dec, short]

theorem serializeFixed_valid (ok : Expands limits h ts out) :
    FixedStream h out (serializeFixed ts) := by
  refine ⟨body fixedLL fixedD ts, List.replicate (padding (low 3 3 ++ body fixedLL fixedD ts).length)
    false, ⟨ts, body_encoding.mpr ⟨fixed_ready ok, rfl⟩, ok⟩, ?_, ?_⟩
  · rw [List.length_replicate]
    exact Nat.mod_lt _ (by decide)
  · rw [serializeFixed, unpack_pack]
    rfl

theorem fixed_roundtrip (ok : Expands limits h ts out) (le : out.length ≤ k) :
    inflateFixed h k (serializeFixed ts) = some out :=
  inflateFixed_iff.mpr ⟨le, serializeFixed_valid ok⟩

/-- Exact payload bit count including BFINAL, BTYPE and end-of-block. -/
def fixedBits (ts : List Token) := (bill (directCharge fixedPrice 1) ts).bits + 10

theorem serialized_size (ts : List Token) :
    (serializeFixed ts).length = (fixedBits ts + 7) / 8 := by
  rw [serializeFixed, pack_length, List.length_append, low_length, fixed_body_length ts 1,
    fixedBits]
  omega

def optimalFixed (h out : Bytes) := serializeFixed (best limits h out fixedBits)
def greedyFixed (h out : Bytes) := serializeFixed (greedy limits h out)

theorem optimalFixed_roundtrip (le : out.length ≤ k) (h : Bytes) :
    inflateFixed h k (optimalFixed h out) = some out :=
  fixed_roundtrip (best_valid ..) le

theorem greedyFixed_roundtrip (le : out.length ≤ k) (h : Bytes) :
    inflateFixed h k (greedyFixed h out) = some out :=
  fixed_roundtrip (greedy_valid ..) le

/-- Byte-optimal among *all* streams admitted by this grammar, including
    alternative padding values and parses the encoder does not select. -/
theorem optimalFixed_min (ok : FixedStream h out xs) :
    (optimalFixed h out).length ≤ xs.length := by
  obtain ⟨payload, pad, ⟨tokens, spec, exp⟩, _, wire⟩ := ok
  obtain ⟨_, rfl⟩ := body_encoding.mp spec
  have len := congrArg List.length wire
  simp only [unpack_length, List.length_append, List.length_cons, List.length_nil,
    fixed_body_length tokens 1] at len
  have le := best_min fixedBits exp
  rw [optimalFixed, serialized_size]
  unfold fixedBits at *
  omega

end RCompress.Deflate
