import RCompress.Formats.Gzip.Header
import RCompress.Formats.Deflate.Encode

namespace RCompress.Gzip
open Wire

def isize (xs : Bytes) := xs.length % 2^32

inductive Member (out : Bytes) : Bytes → Prop where
  | data {h head raw crc size} :
      HeaderSpec h head → Deflate.Stream .complete 32768 [] out raw →
      LEField 4 (CRC.digest out) crc → LEField 4 (isize out) size →
      Member out (head ++ raw ++ crc ++ size)

def readMember (k : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (_,stream) ← readHeader xs
  let (out,r) ← Deflate.readStream .complete 32768 [] k stream
  let (crc,r) ← readLittle 4 r
  let (size,tail) ← readLittle 4 r
  if crc = CRC.digest4 out ∧ size = isize out then some (out,tail) else none

variable {out xs rest : Bytes} {k fuel : Nat}

theorem member_iff : readMember k xs = some (out,rest) ↔
    out.length ≤ k ∧ ∃ front, Member out front ∧ xs = front ++ rest := by
  constructor
  · intro run
    simp only [readMember,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,read_iff,
      Deflate.stream_iff,readLittle_iff,CRC.digest4_eq] at run
    obtain ⟨_,_,⟨ok,rfl⟩,_,_,⟨lim,_,body,rfl⟩,_,_,⟨fit,rfl⟩,_,_,⟨size,rfl⟩,eq⟩ := run
    split at eq
    next valid =>
      cases eq
      obtain ⟨rfl,rfl⟩ := valid
      exact ⟨lim,_,.data (header_shape.mpr ⟨ok,rfl⟩) body
        (leField_iff.mpr ⟨fit,rfl⟩) (leField_iff.mpr ⟨size,rfl⟩),by simp⟩
    next => contradiction
  · rintro ⟨bound,_,spec,rfl⟩
    cases spec with
    | @data h head raw crc size header stream c n =>
      obtain ⟨ok,rfl⟩ := header_shape.mp header
      obtain ⟨fit,rfl⟩ := leField_iff.mp c
      obtain ⟨len,rfl⟩ := leField_iff.mp n
      have hdr (tail : Bytes) := (read_iff (xs := h.bytes ++ tail) (rest := tail)).mpr ⟨ok,rfl⟩
      have payload (tail : Bytes) :=
        (Deflate.stream_iff (xs := raw ++ tail) (suffix := tail)).mpr ⟨bound,_,stream,rfl⟩
      simp [readMember,hdr,payload,readLittle_emit fit,readLittle_emit len,CRC.digest4_eq]

theorem Member.minimum (ok : Member out xs) : 18 ≤ xs.length := by
  cases ok with
  | @data hdr _ _ _ _ h _ c n =>
    obtain ⟨_,rfl⟩ := header_shape.mp h
    simp only [List.length_append,c.1,n.1]
    have := header_min hdr
    omega

/-- Member history and CRC state reset independently. The budget does not. -/
inductive Many : Bytes → Bytes → Prop where
  | nil : Many [] []
  | cons {x y a b} : Member x a → Many y b → Many (x ++ y) (a ++ b)

def File (out xs : Bytes) := xs ≠ [] ∧ Many out xs

def readMany (k : Nat) : Nat → Bytes → Option Bytes
  | 0, xs => if xs = [] then some [] else none
  | n+1, xs => do
    if xs = [] then some [] else
      let (a,tail) ← readMember k xs
      let b ← readMany (k-a.length) n tail
      return a ++ b

theorem many_sound (e : readMany k fuel xs = some out) : out.length ≤ k ∧ Many out xs := by
  induction fuel generalizing k xs out with
  | zero =>
    rw [readMany] at e
    split at e
    next empty => subst xs;cases e;exact ⟨Nat.zero_le _,.nil⟩
    next => contradiction
  | succ n ih =>
    rw [readMany] at e
    split at e
    next empty => subst xs;cases e;exact ⟨Nat.zero_le _,.nil⟩
    next =>
      obtain ⟨⟨a,tail⟩,first,more⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨b,later,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨le,_,member,rfl⟩ := member_iff.mp first
      obtain ⟨length,rest⟩ := ih later
      exact ⟨by change (a ++ b).length ≤ k; rw [List.length_append]; omega,.cons member rest⟩

theorem Many.read (ok : Many out xs) (bound : out.length ≤ k) (enough : xs.length / 18 ≤ fuel) :
    readMany k fuel xs = some out := by
  induction ok generalizing k fuel with
  | nil => cases fuel <;> simp [readMany]
  | @cons x y a b first _ ih =>
    have size := first.minimum
    rw [List.length_append] at enough bound
    cases fuel with
    | zero => omega
    | succ n =>
      have step := (member_iff (xs := a ++ b) (rest := b) (k := k)).mpr ⟨by omega,_,first,rfl⟩
      have tail := ih (k := k-x.length) (fuel := n) (by omega) (by omega)
      have ne : a ++ b ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_append]; omega)
      simp only [readMany,ne,↓reduceIte,step,Option.bind_eq_bind,Option.bind_some,
        tail,Option.pure_def]

def decode (k : Nat) (xs : Bytes) :=
  if xs = [] then none else readMany k (xs.length/18) xs

theorem decode_iff : decode k xs = some out ↔ out.length ≤ k ∧ File out xs := by
  constructor
  · intro run
    rw [decode] at run
    split at run
    next => contradiction
    next ne => exact ⟨(many_sound run).1,ne,(many_sound run).2⟩
  · rintro ⟨bound,ne,h⟩
    rw [decode,ite_eq_right ne]
    exact h.read bound (Nat.le_refl _)

theorem Many.append {a b x y : Bytes} (left : Many x a) (right : Many y b) :
    Many (x ++ y) (a ++ b) := by
  induction left with
  | nil => exact right
  | cons first _ ih => rw [List.append_assoc,List.append_assoc];exact .cons first ih

def wrap (header : Header) (out raw : Bytes) :=
  header.bytes ++ raw ++ little 4 (CRC.digest4 out) ++ little 4 (isize out)

theorem wrap_spec {header : Header} {raw : Bytes} (h : header.Valid)
    (r : Deflate.Stream .complete 32768 [] out raw) : Member out (wrap header out raw) := by
  rw [wrap,CRC.digest4_eq]
  exact .data (header_shape.mpr ⟨h,rfl⟩) r (leField_iff.mpr ⟨CRC.bound _,rfl⟩)
    (leField_iff.mpr ⟨Nat.mod_lt _ (by decide : 0 < 2^32),rfl⟩)

theorem Member.file (ok : Member out xs) : File out xs :=
  ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) ok.minimum),
    by simpa using Many.cons ok Many.nil⟩

def encode (xs : Bytes) := wrap {} xs (Deflate.store xs)

theorem roundtrip (le : xs.length ≤ k) : decode k (encode xs) = some xs :=
  decode_iff.mpr ⟨le,(wrap_spec default_valid (Deflate.store_valid ..)).file⟩

end RCompress.Gzip
