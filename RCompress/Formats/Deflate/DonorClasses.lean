import RCompress.Formats.Deflate.DCompactModel

namespace RCompress.Deflate.Variant.Donor.Proposal
open LZ Wire RCompress.Deflate.Dynamic

def launch {b : Books} (base : Base b) (ts : List Token) :=
  (Compact.memo base ts).map fun x =>
    let h := Describe.Zeros.coder.encode (revise base x.property)
    pack ((piece base x.property ts h).bits 0 true)

def eligible (b : Books) := ordinary b = 0 ∧ 0 < extension b

instance (b : Books) : Decidable (eligible b) := by unfold eligible;infer_instance

def input (ts : List Token) := Learn.book true ts

theorem prepared {ts : List Token} (ok : eligible (input ts)) : Base (input ts) :=
  ⟨Training.counts _,Training.legal _,ok⟩

def attempt (ts : List Token) :=
  if ok : eligible (input ts) then launch (prepared ok) ts else none

def regular (ts : List Token) := Describe.raw Describe.Zeros.coder ts

def compare (base : Bytes) (candidate : Option Bytes) :=
  match candidate with
  | none => base
  | some xs => if xs.length < base.length then xs else base

def choose (ts : List Token) := compare (regular ts) (attempt ts)

variable {b : Books} {ts : List Token}

theorem run (base : Base b) (ts : List Token) :
    launch base ts = some (pack ((Compact.result base ts).bits 0 true)) := by
  rw [launch,Compact.selected];rfl

theorem comparison (ts : List Token) : (choose ts).length ≤ (regular ts).length ∧
    ∀ xs, attempt ts = some xs → (choose ts).length ≤ xs.length := by
  rw [choose,compare.eq_def]
  split
  next h => simp [h]
  next h => split <;> simp [h] <;> omega

end RCompress.Deflate.Variant.Donor.Proposal

namespace RCompress.Deflate.Variant.Donor.Proposal
open LZ Wire RCompress.Deflate.Dynamic

variable {h xs ys : Bytes} {ts : List Token}

theorem proposal (valid : Expands limits h ts xs) (hit : attempt ts = some ys) :
    Stream .complete 32768 h xs ys := by
  unfold attempt at hit
  split at hit
  next ok =>
    rw [run] at hit
    cases hit
    have events := Learn.safe (fixed_ready valid) true
    have part := Compact.wire (prepared ok) events 0 true
    exact (StreamBits.last ((Live.block_eq (w := 32768) (h := h) (out := xs)).mpr ⟨ts,part,valid⟩)).pack
  next => contradiction

theorem chosen (valid : Expands limits h ts xs) :
    Stream .complete 32768 h xs (choose ts) := by
  have basic : Stream .complete 32768 h xs (regular ts) := Describe.raw_ok _ valid
  rw [choose,compare.eq_def]
  split
  · exact basic
  next hit =>
    split
    · exact proposal valid hit
    · exact basic

theorem optimum (valid : Expands limits h ts xs) (ok : eligible (input ts))
    {x : Choice} (can : Can (input ts) x)
    {head data : Bits} (header : HeaderSpec .complete (revise (prepared ok) can) head)
    (spelling : BodySpec (revise (prepared ok) can).ll (revise (prepared ok) can).dd ts data) :
    (choose ts).length ≤ (pack ((Splice.Piece.dynamic (head++data)).bits 0 true)).length := by
  have found : attempt ts = some (pack ((Compact.result (prepared ok) ts).bits 0 true)) := by
    rw [attempt,dite_eq_left ok,run]
  apply Nat.le_trans ((comparison ts).2 _ found)
  have cost := Compact.minimum (prepared ok) (Learn.safe (fixed_ready valid) true) can header spelling 0
  rw [pack_length,pack_length,Splice.Piece.size,Splice.Piece.size]
  omega

end RCompress.Deflate.Variant.Donor.Proposal

namespace RCompress.Deflate.Variant.Donor.Proposal

def gz (source : Training.Source) (xs : Bytes) :=
  Gzip.wrap {} xs (choose (source.tokens [] xs))

def zz (source : Training.Source) (d : Option Bytes) (level : Nat) (xs : Bytes) :=
  Zlib.wrap d level xs (choose (source.tokens (d.getD []) xs))

theorem gzip (source : Training.Source) (xs : Bytes) :
    Gzip.decode xs.length (gz source xs) = some xs :=
  Gzip.decode_iff.mpr ⟨Nat.le_refl _,
    (Gzip.wrap_spec Gzip.default_valid (chosen (source.valid [] xs))).file⟩

theorem zlib (source : Training.Source) (d : Option Bytes) (level : Nat) (xs : Bytes) :
    Zlib.decode d xs.length (zz source d level xs) = some xs :=
  Zlib.decode_iff.mpr ⟨Nat.le_refl _,Zlib.wrap_valid level (chosen (source.valid _ xs))⟩

end RCompress.Deflate.Variant.Donor.Proposal

namespace RCompress.Deflate.Variant.Donor.Proposal
open LZ

def synthetic (m n symbols : Nat) : Bytes × List Token :=
  let data := (List.range (symbols+1)).map UInt8.ofNat
  let final := UInt8.ofNat symbols
  (data ++ List.replicate (258*m+257*n) final,
   data.map Token.lit ++ List.replicate m (.copy 1 258) ++ List.replicate n (.copy 1 257))

def cases : List (Nat × Nat × Nat) :=
  [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(1,31,0),(1,9,3),(2,7,15),
    (8,1,63),(1,0,255),(32,17,255)]

end RCompress.Deflate.Variant.Donor.Proposal
