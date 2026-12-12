import RCompress.Formats.Deflate.Encode
import RCompress.Algorithms.AdlerBatch

namespace RCompress.Zlib
open Wire

structure Header where
  info : Nat
  level : Nat
  preset : Bool
  check : Nat
  deriving Repr, DecidableEq, BEq

namespace Header

def cmf (h : Header) := 16*h.info + 8
def flags (h : Header) := 64*h.level + 32*h.preset.toNat + h.check
def window (h : Header) := 2^(8+h.info)

def Valid (h : Header) :=
  h.info ≤ 7 ∧ h.level < 4 ∧ h.check < 32 ∧ (256*h.cmf + h.flags) % 31 = 0

def bytes (h : Header) : Bytes := [UInt8.ofNat h.cmf,UInt8.ofNat h.flags]

def read : ByteReader Header
  | a :: b :: tail =>
    let u := a.toNat
    let v := b.toNat
    if u%16 = 8 ∧ u/16 ≤ 7 ∧ (256*u+v)%31 = 0 then
      some (⟨u/16,v/64,decide (v/32%2=1),v%32⟩,tail)
    else none
  | _ => none

theorem read_bytes {h : Header} (ok : h.Valid) (tail : Bytes) :
    read (h.bytes ++ tail) = some (h,tail) := by
  rcases h with ⟨i,l,p,c⟩
  cases p <;> simp [Valid,cmf,flags,bytes,read,UInt8.toNat_ofNat'] at * <;> grind

theorem read_iff {h : Header} {xs rest : Bytes} :
    read xs = some (h,rest) ↔ h.Valid ∧ xs = h.bytes ++ rest := by
  constructor
  · intro e
    unfold read at e
    split at e
    next a b tail =>
      dsimp only at e
      split at e
      next gate =>
        cases e
        have u : a.toNat < 256 := a.toNat_lt
        have v : b.toNat < 256 := b.toNat_lt
        have cm : 16*(a.toNat/16)+8 = a.toNat := by omega
        have fl : 64*(b.toNat/64)+32*(decide (b.toNat/32%2 = 1)).toNat + b.toNat%32 =
            b.toNat := by
          by_cases bit : b.toNat/32%2 = 1 <;> simp [bit] <;> omega
        simp only [Valid,bytes,cmf,flags,cm,fl,UInt8.ofNat_toNat]
        exact ⟨⟨gate.2.1,by omega,by omega,gate.2.2⟩,rfl⟩
      next => contradiction
    next => contradiction
  · rintro ⟨ok,rfl⟩
    exact read_bytes ok _

def make (level : Nat) (preset : Bool) : Header :=
  let f := 64*(level%4) + 32*preset.toNat
  ⟨7,level%4,preset,(31 - (256*120+f)%31)%31⟩

theorem make_valid (level : Nat) (preset : Bool) : (make level preset).Valid := by
  simp only [make,Valid,cmf,flags]
  omega

end Header

/-- A supplied dictionary is used only under FDICT. The identifier covers
    the complete dictionary, before retaining a window suffix. -/
inductive Seed (supplied : Option Bytes) : Bool → Bytes → Bytes → Prop where
  | bare : Seed supplied false [] []
  | dict {d id} : supplied = some d → BEField 4 (Adler.digest d) id → Seed supplied true d id

def readSeed (supplied : Option Bytes) (flag : Bool) (xs : Bytes) : Option (Bytes × Bytes) := do
  if flag then
    let dict ← supplied
    let (id,tail) ← readBig 4 xs
    if id = Adler.checksum dict then some (dict,tail) else none
  else some ([],xs)

variable {supplied : Option Bytes} {flag : Bool} {h : Header} {xs out dict rest : Bytes} {k : Nat}

theorem seed_iff :
    readSeed supplied flag xs = some (dict,rest) ↔ ∃ front, Seed supplied flag dict front ∧
      xs = front ++ rest := by
  constructor
  · intro e
    rw [readSeed] at e
    split at e
    next on =>
      subst flag
      obtain ⟨d,value,more⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨id,t⟩,field,last⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨fits,rfl⟩ := readBig_iff.mp field
      simp only [Adler.checksum_eq] at last
      split at last
      next ok =>
        cases last
        subst id
        exact ⟨_,.dict value (beField_iff.mpr ⟨fits,rfl⟩),rfl⟩
      next => contradiction
    next off =>
      cases flag <;> first | contradiction | (cases e; exact ⟨_,.bare,rfl⟩)
  · rintro ⟨_,seed,rfl⟩
    cases seed with
    | bare => rfl
    | dict provided field =>
      obtain ⟨fit,rfl⟩ := beField_iff.mp field
      simp [readSeed,provided,readBig_emit fit,Adler.checksum_eq]

inductive Stream (supplied : Option Bytes) (out : Bytes) : Bytes → Prop where
  | data {h : Header} {seed history payload sum} :
    h.Valid → Seed supplied h.preset history seed →
    Deflate.Stream .complete h.window history out payload →
    BEField 4 (Adler.digest out) sum →
    Stream supplied out (h.bytes ++ seed ++ payload ++ sum)

def read (supplied : Option Bytes) (k : Nat) (xs : Bytes) : Option (Bytes × Bytes) := do
  let (h,r) ← Header.read xs
  let (history,r) ← readSeed supplied h.preset r
  let (out,r) ← Deflate.readStream .complete h.window history k r
  let (sum,tail) ← readBig 4 r
  if sum = Adler.checksum out then some (out,tail) else none

theorem read_iff : read supplied k xs = some (out,rest) ↔
    out.length ≤ k ∧ ∃ front, Stream supplied out front ∧ xs = front ++ rest := by
  constructor
  · intro e
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff, Prod.exists,
      Header.read_iff,seed_iff,Deflate.stream_iff,readBig_iff,Adler.checksum_eq] at e
    obtain ⟨hdr,_,⟨ok,rfl⟩,_,_,⟨_,seed,rfl⟩,_,_,⟨le,_,raw,rfl⟩,_,_,⟨fit,rfl⟩,eq⟩ := e
    split at eq
    next valid =>
      cases eq
      subst_vars
      exact ⟨le,_,.data ok seed raw (beField_iff.mpr ⟨fit,rfl⟩),by simp⟩
    next => contradiction
  · rintro ⟨le,_,spec,rfl⟩
    cases spec with
    | @data h seed history payload sum ok pre raw field =>
      obtain ⟨fit,rfl⟩ := beField_iff.mp field
      have a := (seed_iff (xs := seed ++ (payload ++ (big 4 (Adler.digest out) ++ rest)))
        (rest := payload ++ (big 4 (Adler.digest out) ++ rest))).mpr ⟨_,pre,rfl⟩
      have b := (Deflate.stream_iff (xs := payload ++ (big 4 (Adler.digest out) ++ rest))
        (suffix := big 4 (Adler.digest out) ++ rest)).mpr ⟨le,_,raw,rfl⟩
      simp [read,Header.read_bytes ok,a,b,readBig_emit fit,Adler.checksum_eq]

def decode (supplied : Option Bytes) (k : Nat) (xs : Bytes) : Option Bytes := do
  let (out,tail) ← read supplied k xs
  if tail = [] then some out else none

theorem decode_iff : decode supplied k xs = some out ↔ out.length ≤ k ∧ Stream supplied out xs := by
  constructor
  · intro e
    obtain ⟨⟨_,r⟩,body,done⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨le,_,spec,rfl⟩ := read_iff.mp body
    dsimp only at done
    split at done
    next eq => cases done; subst r; rw [List.append_nil]; exact ⟨le,spec⟩
    next => contradiction
  · rintro ⟨le,spec⟩
    have h := (read_iff (xs := xs) (rest := [])).mpr ⟨le,_,spec,(List.append_nil _).symm⟩
    simp [decode,h]

def dictID : Option Bytes → Bytes
  | none => []
  | some d => big 4 (Adler.checksum d)

def wrap (preset : Option Bytes) (level : Nat) (out raw : Bytes) :=
  (Header.make level preset.isSome).bytes ++ dictID preset ++ raw ++ big 4 (Adler.checksum out)

theorem wrap_valid {raw : Bytes} (level : Nat)
    (valid : Deflate.Stream .complete 32768 (supplied.getD []) out raw) :
    Stream supplied out (wrap supplied level out raw) := by
  rw [wrap,Adler.checksum_eq]
  apply Stream.data (h := Header.make level supplied.isSome) (history := supplied.getD [])
    (Header.make_valid ..) _ valid (beField_iff.mpr ⟨Adler.digest_bound out,rfl⟩)
  cases supplied with
  | none => exact .bare
  | some d =>
    rw [dictID,Adler.checksum_eq]
    exact .dict rfl (beField_iff.mpr ⟨Adler.digest_bound d,rfl⟩)

def encode (xs : Bytes) := wrap none 0 xs (Deflate.store xs)

theorem roundtrip (le : xs.length ≤ k) : decode none k (encode xs) = some xs :=
  decode_iff.mpr ⟨le,wrap_valid 0 (Deflate.store_valid ..)⟩

end RCompress.Zlib
