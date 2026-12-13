import RCompress.Formats.Gzip.Member
import RCompress.Algorithms.CRCLadder

namespace RCompress.Gzip.Symbolic
open Wire LZ

def target (h : Bytes) (d n : Nat) := h ++ periodic h d n

/-- Collect the three states in order in one checksum pass over h. -/
def predict (h : Bytes) (d n : Nat) :=
  let cut := h.length-d
  let r := n%d
  let tail := h.drop cut
  let p := CRC.sliced CRC.init (h.take cut)
  let y := CRC.sliced p (tail.take r)
  let s := CRC.sliced y (tail.drop r)
  CRC.finish ((CRC.scheduleWith CRC.shortFactor).copy d n p s y)

def raw (h : Bytes) (d n : Nat) :=
  Deflate.storedBlock false h ++ pack (Deflate.fixedBlock true [.copy d n])

def render (header : Header) (h : Bytes) (d n : Nat) :=
  header.bytes ++ raw h d n ++ little 4 (predict h d n) ++ little 4 ((h.length+n)%2^32)

def encode (h : Bytes) (d n : Nat) :=
  if h.length ≤ 65535 ∧ 0 < d ∧ d ≤ h.length ∧ d ≤ 32768 ∧ 3 ≤ n ∧ n ≤ 258 then
    some (render {} h d n)
  else none

variable {d n : Nat} {h wire : Bytes}

theorem exact (pos : 0 < d) (fit : d ≤ h.length) (n : Nat) :
    predict h d n = CRC.digest (target h d n) := by
  have sem := (CRC.shortPreserves CRC.init).interval
    (periodic_spec (n := n) pos fit) (Nat.le_refl _)
  simp only [periodic_length,List.take_add] at sem
  have eq : (periodic h d n).take n = periodic h d n := by
    exact List.take_of_length_le (by simp)
  rw [eq] at sem
  simp only [predict,CRC.sliced_eq,← CRC.append,List.append_assoc,List.take_append_drop]
  exact congrArg CRC.finish sem

theorem stream (short : h.length ≤ 65535) (pos : 0 < d) (fit : d ≤ h.length)
    (distance : d ≤ 32768) (lo : 3 ≤ n) (hi : n ≤ 258) :
    Deflate.Stream .complete 32768 [] (target h d n) (raw h d n) := by
  have head := Deflate.stored_spec short (by decide : 0%8 = 0) false [] 32768 .complete
  have step : Step Deflate.limits h (.copy d n) (periodic h d n) :=
    ⟨⟨distance,by omega,lo,hi⟩,periodic_length,periodic_spec pos fit⟩
  have only : Expands Deflate.limits ([]++h) [.copy d n] (periodic h d n) := by
    simpa only [List.nil_append,List.append_nil] using Expands.cons step (Expands.nil _)
  have ok := (Deflate.StreamBits.cons head
    (.last (Deflate.fixed_block only .complete true _))).pack
  rw [pack_append] at ok
  exact ok

theorem member {header : Header} (valid : header.Valid)
    (short : h.length ≤ 65535) (pos : 0 < d) (fit : d ≤ h.length)
    (distance : d ≤ 32768) (lo : 3 ≤ n) (hi : n ≤ 258) :
    Member (target h d n) (render header h d n) := by
  have size : isize (target h d n) = (h.length+n)%2^32 := by simp [isize,target]
  have ok := wrap_spec valid (stream short pos fit distance lo hi)
  rw [wrap,CRC.digest4_eq,size,← exact pos fit] at ok
  exact ok

theorem roundtrip (encoded : encode h d n = some wire) (k : Nat) :
    decode k wire = some (target h d n) ↔ h.length+n ≤ k := by
  rw [encode] at encoded
  split at encoded
  next yes =>
    cases encoded
    obtain ⟨a,b,c,e,f,g⟩ := yes
    rw [decode_iff,and_iff_left (member default_valid a b c e f g).file]
    simp [target]
  next => contradiction

end RCompress.Gzip.Symbolic
