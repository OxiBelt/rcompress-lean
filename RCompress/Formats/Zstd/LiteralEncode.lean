import RCompress.Formats.Zstd.Literals
import RCompress.Formats.Zstd.Huffman.DualEncode

namespace RCompress.Zstd.Literals
open Wire Huffman

def rawHeader (k n : Nat) :=
  pack (if n < 32 then low 2 k ++ [false] ++ low 5 n
    else if n < 4096 then low 2 k ++ [true,false] ++ low 12 n
    else low 2 k ++ [true,true] ++ low 20 n)

theorem BitsSpec.pack {h : Header} {bs : Bits} (ok : BitsSpec h bs) : HeaderSpec h (Wire.pack bs) := by
  rw [HeaderSpec,unpack_pack,align_already ok.bound.1]
  exact ok

theorem raw_header {k n : Nat} (kind : k < 2) (cap : n ≤ 131072) :
    HeaderSpec (raw k n) (rawHeader k n) := by
  rw [rawHeader]
  split
  · exact (BitsSpec.small kind (by omega)).pack
  split
  · exact (BitsSpec.medium kind (by omega)).pack
  · exact (BitsSpec.large kind (by omega)).pack

def store (xs : Bytes) :=
  if 1 < xs.length ∧ xs = List.replicate xs.length (xs.headD 0) then
    rawHeader 1 xs.length ++ [xs.headD 0]
  else rawHeader 0 xs.length ++ xs

theorem store_spec (prior : Option Book) {xs : Bytes} (le : xs.length ≤ 131072) :
    Section prior xs prior (store xs) := by
  rw [store]
  split
  next hit =>
    apply Section.block (raw_header (k := 1) (by decide) le) rfl
    have h := Data.run (prior := prior) (h := raw 1 xs.length) (x := xs.headD 0) rfl
    exact (congrArg (fun out => Data prior (raw 1 xs.length) out prior [xs.headD 0]) hit.2).mpr h
  next => exact .block (raw_header (k := 0) (by decide) le) rfl (.raw rfl rfl)

def format (four : Bool) (n m : Nat) :=
  if four then
    if max n m < 1024 then 1 else if max n m < 16384 then 2 else 3
  else 0

def header (k n m : Nat) (four : Bool) :=
  let f := format four n m
  pack (low 2 k ++ low 2 f ++ low (extent f) n ++ low (extent f) m)

/-- Only a one-stream header is restricted to ten-bit sizes. -/
def Encodable (n m : Nat) (four : Bool) :=
  if four then 6 ≤ n ∧ 6 ≤ m ∧ n < 262144 ∧ m < 262144 else n < 1024 ∧ m < 1024

instance (n m : Nat) (four : Bool) : Decidable (Encodable n m four) := by
  cases four <;> simp [Encodable] <;> infer_instance

theorem coded_header {k n m : Nat} {four : Bool} (lo : 2 ≤ k) (hi : k < 4)
    (ok : Encodable n m four) : HeaderSpec ⟨k,n,m,four⟩ (header k n m four) := by
  cases four with
  | false =>
    have h : n < 1024 ∧ m < 1024 := ok
    exact (BitsSpec.coded (f := 0) lo hi (by decide) h.1 h.2 (Or.inl rfl)).pack
  | true =>
    have h : 6 ≤ n ∧ 6 ≤ m ∧ n < 262144 ∧ m < 262144 := ok
    simp only [header,format,↓reduceIte]
    split
    · exact (BitsSpec.coded (f := 1) (n := n) (m := m) lo hi (by decide)
        (show n < 1024 by omega) (show m < 1024 by omega) (Or.inr ⟨h.1,h.2.1⟩)).pack
    split
    · exact (BitsSpec.coded (f := 2) (n := n) (m := m) lo hi (by decide)
        (show n < 16384 by omega) (show m < 16384 by omega) (Or.inr ⟨h.1,h.2.1⟩)).pack
    · exact (BitsSpec.coded (f := 3) lo hi (by decide)
        h.2.2.1 h.2.2.2 (Or.inr ⟨h.1,h.2.1⟩)).pack

def packStreams (b : Book) (four : Bool) (xs : Bytes) : Bytes :=
  if four then writeFour b.alphabet xs else writeStream b.alphabet xs

theorem streams_valid {b : Book} {xs : Bytes} {k m : Nat} {four : Bool}
    (supported : Supported b.alphabet xs) (le : xs.length ≤ 131072)
    (depth : b.depth ≤ 11) (cap : Encodable xs.length m four) :
    Streams ⟨k,xs.length,m,four⟩ b xs (packStreams b four xs) := by
  cases four
  · exact stream_exact.mp (stream_roundtrip supported)
  · have lower : 6 ≤ xs.length := (show 6 ≤ xs.length ∧ 6 ≤ m ∧ xs.length < 262144 ∧
        m < 262144 from cap).1
    exact four_exact.mp (four_roundtrip supported lower le (b.maxWidth depth))

def fresh (b : Book) (description : Bytes) (four : Bool) (xs : Bytes) :=
  let data := description ++ packStreams b four xs
  header 2 xs.length data.length four ++ data

def reuse (b : Book) (four : Bool) (xs : Bytes) :=
  let data := packStreams b four xs
  header 3 xs.length data.length four ++ data

theorem fresh_spec {b : Book} {xs description : Bytes} {four : Bool}
    (prior : Option Book) (desc : BookSpec b description)
    (supported : Supported b.alphabet xs) (le : xs.length ≤ 131072)
    (cap : Encodable xs.length (description ++ packStreams b four xs).length four) :
    Section prior xs (some b) (fresh b description four xs) := by
  have depth : b.depth ≤ 11 := by obtain ⟨_,_,ok⟩ := desc; exact ok.2.1
  exact .block (coded_header (k := 2) (by decide) (by decide) cap) rfl
    (.fresh rfl desc (streams_valid supported le depth cap))

theorem reuse_spec {b : Book} {xs : Bytes} {four : Bool}
    (depth : b.depth ≤ 11) (supported : Supported b.alphabet xs) (le : xs.length ≤ 131072)
    (cap : Encodable xs.length (packStreams b four xs).length four) :
    Section (some b) xs (some b) (reuse b four xs) :=
  .block (coded_header (k := 3) (by decide) (by decide) cap) rfl
    (.reuse rfl rfl (streams_valid supported le depth cap))

end RCompress.Zstd.Literals
