import RCompress.Formats.Zlib.ZlibSeal
import RCompress.Formats.Deflate.Fields

namespace RCompress.Zlib.Symbolic
open Wire LZ Deflate

def bytes (d n : Nat) := (fixedPrice (.copy d n)+17)/8

theorem length (d n : Nat) : (code d n).length = bytes d n := by
  rw [code,pack_length,fixedBlock,List.length_cons,List.length_cons,List.length_cons,
    fixed_body_length _ 1]
  change (fixedPrice (.copy d n)+0+7+1+1+1+7)/8 = _
  rw [bytes]

variable {h wire : Bytes} {d n : Nat}

theorem price (pos : 0 < d) (distance : d ≤ 32768) (lo : 3 ≤ n) (hi : n ≤ 258) :
    3 ≤ bytes d n ∧ bytes d n ≤ 6 := by
  have ok : permitted fixedLL fixedD (some (.copy d n)) := by
    have a := length_range lo hi
    have b := distance_range pos distance
    exact ⟨lo,hi,pos,distance,show lengthSymbol n < 288 by omega,show Band.find d offsets < 32 by omega⟩
  obtain ⟨eq,le⟩ := Packed.token_bits ok
  rw [eq] at le
  have low : 12 ≤ fixedPrice (.copy d n) := by
    simp only [fixedPrice,symbolWidth]
    split <;> repeat' first | omega | split
  unfold bytes;omega

def output (pre : Bool) (h : Bytes) (d n : Nat) :=
  if pre then periodic h d n else Gzip.Symbolic.target h d n

def encode (pre : Bool) (h : Bytes) (d n : Nat) :=
  if (pre ∨ h.length ≤ 65535) ∧ 0 < d ∧ d ≤ h.length ∧ d ≤ 32768 ∧ 3 ≤ n ∧ n ≤ 258 then
    some (if pre then preset h d n else plain h d n)
  else none

theorem roundtrip {pre : Bool} (ok : encode pre h d n = some wire) (k : Nat) :
    decode (if pre then some h else none) k wire = some (output pre h d n) ↔
      (if pre then n else h.length+n) ≤ k := by
  rw [encode] at ok;split at ok
  next legal =>
    cases ok
    obtain ⟨a,b,c,e,f,g⟩ := legal
    rw [decode_iff]
    cases pre
    · have s := noSeed (a.resolve_left (by decide)) b c e f g
      simp only [output,Bool.false_eq_true,↓reduceIte,and_iff_left s]
      simp [Gzip.Symbolic.target]
    · simp only [output,↓reduceIte,and_iff_left (useSeed b c e f g),periodic_length]
  next => contradiction

theorem measured {pre : Bool} (ok : encode pre h d n = some wire) :
    wire.length = (if pre then 10 else 11+h.length)+bytes d n ∧
      3 ≤ bytes d n ∧ bytes d n ≤ 6 := by
  rw [encode] at ok;split at ok
  next legal =>
    cases ok
    obtain ⟨_,b,_,e,f,g⟩ := legal
    refine ⟨?_,price b e f g⟩
    cases pre
    · simp only [Bool.false_eq_true,↓reduceIte,plain,field,Gzip.Symbolic.raw,List.length_append,
        stored_length,big_length]
      change 2+(5+h.length+(code d n).length)+4 = _
      rw [length];omega
    · simp only [↓reduceIte,preset,field,List.length_append,big_length]
      change 2+4+(code d n).length+4 = _
      rw [length];omega
  next => contradiction

end RCompress.Zlib.Symbolic
