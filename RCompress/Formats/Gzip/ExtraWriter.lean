import RCompress.Formats.Gzip.GExtraModel

namespace RCompress.Gzip

structure Metadata where
  base : Base := {}
  fields : List Subfield := []
  name : Bytes := []
  comment : Bytes := []
  deriving DecidableEq, BEq, Repr

namespace Metadata

def lower (m : Metadata) : Header :=
  ⟨m.base,Subfields.bytes m.fields,m.name,m.comment⟩

def Valid (m : Metadata) := m.lower.Valid ∧ Subfields.legal m.fields

/-- Check agreement and lengths before constructing the extra field. -/
def check (m : Metadata) : Bool :=
  let n := 4*m.fields.length+Subfields.mass m.fields
  decide (m.base.flags.toNat < 32 ∧ m.base.time < 2^32) &&
    (if m.base.flag 2 then decide (n < 65536) else n == 0) &&
    m.fields.all (fun x => x.second != 0 && decide (x.data.length < 65536)) &&
    (if m.base.flag 3 then !m.name.contains 0 else m.name.isEmpty) &&
    (if m.base.flag 4 then !m.comment.contains 0 else m.comment.isEmpty)

variable {m : Metadata} {h : Header} {xs tail : Bytes}

theorem checked : check m = true ↔ m.Valid := by
  simp only [check,Valid,lower,Header.Valid,Base.Valid,Subfields.legal,Subfield.Valid,Extra,Text,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne,Subfields.account,
    ← List.length_eq_zero_iff (l := Subfields.bytes m.fields)]
  split <;> split <;> split <;> simp <;> grind

def lift (h : Header) : Option Metadata := do
  let fields ← Subfields.parse h.extra
  return ⟨h.base,fields,h.name,h.comment⟩

theorem identity : lift h = some m ↔ h = m.lower ∧ Subfields.legal m.fields := by
  cases h;cases m
  simp only [lift,lower,Option.bind_eq_bind,Option.bind_eq_some_iff,Subfields.exact,
    Subfields.spelling,Option.pure_def,Option.some.injEq,Metadata.mk.injEq,Header.mk.injEq]
  constructor
  · rintro ⟨_,⟨ok,rfl⟩,rfl,rfl,rfl,rfl⟩;exact ⟨⟨rfl,rfl,rfl,rfl⟩,ok⟩
  · rintro ⟨⟨rfl,rfl,rfl,rfl⟩,ok⟩;exact ⟨_,⟨ok,rfl⟩,rfl,rfl,rfl,rfl⟩

def read (xs : Bytes) : Option (Metadata × Bytes) := do
  let (h,r) ← readHeader xs
  return (← lift h,r)

theorem exact :
    read xs = some (m,tail) ↔ m.Valid ∧ xs = m.lower.bytes++tail := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,read_iff,
    identity,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨ok,rfl⟩,_,⟨rfl,good⟩,rfl,rfl⟩
    exact ⟨⟨ok,good⟩,rfl⟩
  · rintro ⟨⟨ok,good⟩,rfl⟩
    exact ⟨_,_,⟨ok,rfl⟩,_,⟨rfl,good⟩,rfl,rfl⟩

end Metadata
end RCompress.Gzip

namespace RCompress.Gzip.Metadata
open Wire

inductive Record (m : Metadata) (out : Bytes) : Bytes → Prop where
  | member {head raw sum count} :
      HeaderSpec m.lower head → Subfields.Sequence m.fields m.lower.extra →
      Deflate.Stream .complete 32768 [] out raw →
      LEField 4 (CRC.digest out) sum → LEField 4 (isize out) count →
      Record m out (head++raw++sum++count)

variable {m : Metadata} {out xs tail : Bytes} {k : Nat}

theorem project (ok : Record m out xs) : Member out xs := by
  cases ok with
  | member header _ stream digest size => exact .data header stream digest size

def receive (k : Nat) (xs : Bytes) : Option (Metadata × Bytes × Bytes) := do
  let (m,body) ← read xs
  let (out,r) ← Deflate.readStream .complete 32768 [] k body
  let (sum,r) ← readLittle 4 r
  let (size,tail) ← readLittle 4 r
  if sum = CRC.digest4 out ∧ size = isize out then some (m,out,tail) else none

theorem record_iff :
    receive k xs = some (m,out,tail) ↔
      out.length ≤ k ∧ ∃ front, Record m out front ∧ xs = front++tail := by
  constructor
  · intro got
    simp only [receive,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,exact,
      Deflate.stream_iff,readLittle_iff,CRC.digest4_eq] at got
    obtain ⟨_,_,⟨⟨ok,valid⟩,rfl⟩,_,_,⟨le,_,raw,rfl⟩,_,_,⟨fit,rfl⟩,_,_,⟨size,rfl⟩,run⟩ := got
    split at run
    next yes =>
      cases run
      obtain ⟨rfl,rfl⟩ := yes
      exact ⟨le,_,.member (header_shape.mpr ⟨ok,rfl⟩) (Subfields.spelling.mpr ⟨valid,rfl⟩)
        raw (leField_iff.mpr ⟨fit,rfl⟩) (leField_iff.mpr ⟨size,rfl⟩),by simp⟩
    next => contradiction
  · rintro ⟨le,_,proof,rfl⟩
    cases proof with
    | @member head raw sum count header parts body digest len =>
      obtain ⟨ok,rfl⟩ := header_shape.mp header
      obtain ⟨fit,rfl⟩ := leField_iff.mp digest
      obtain ⟨size,rfl⟩ := leField_iff.mp len
      have first (r : Bytes) := (exact (xs := m.lower.bytes++r) (tail := r)).mpr
        ⟨⟨ok,(Subfields.spelling.mp parts).1⟩,rfl⟩
      have next (r : Bytes) := (Deflate.stream_iff (xs := raw++r) (suffix := r)).mpr
        ⟨le,_,body,rfl⟩
      simp [receive,first,next,readLittle_emit fit,readLittle_emit size,CRC.digest4_eq]

theorem compatible (ok : receive k xs = some (m,out,tail)) :
    readMember k xs = some (out,tail) := by
  obtain ⟨le,_,good,rfl⟩ := record_iff.mp ok
  exact member_iff.mpr ⟨le,_,project good,rfl⟩

end RCompress.Gzip.Metadata

namespace RCompress.Gzip.Metadata
open Wire Deflate.Training

variable {m : Metadata} {out raw data : Bytes} {k : Nat}

theorem wrapped (valid : m.Valid) (payload : Deflate.Stream .complete 32768 [] out raw) :
    Record m out (wrap m.lower out raw) := by
  rw [wrap,CRC.digest4_eq]
  exact .member (header_shape.mpr ⟨valid.1,rfl⟩)
    (Subfields.spelling.mpr ⟨valid.2,rfl⟩) payload
    (leField_iff.mpr ⟨CRC.bound _,rfl⟩)
    (leField_iff.mpr ⟨Nat.mod_lt _ (by decide : 0 < 2^(8*4)),rfl⟩)

def write (p : Source) (m : Metadata) (xs : Bytes) : Option Bytes :=
  if m.check then some (wrap m.lower xs (compress p [] xs)) else none

theorem written (p : Source) :
    write p m out = some data ↔ m.Valid ∧ data = wrap m.lower out (compress p [] out) := by
  rw [write]
  split
  next yes => simp [checked.mp yes,eq_comm]
  next no => simp [show ¬ m.Valid from fun ok => no (checked.mpr ok)]

theorem member {p : Source} (ok : write p m out = some data) : Record m out data := by
  obtain ⟨v,rfl⟩ := (written _).mp ok
  exact wrapped v (Deflate.Training.valid ..)

theorem roundtrip {p : Source} (ok : write p m out = some data)
    (le : out.length ≤ k) (suffix : Bytes) :
    receive k (data++suffix) = some (m,out,suffix) :=
  record_iff.mpr ⟨le,_,member ok,rfl⟩

theorem file {p : Source} (ok : write p m out = some data) (le : out.length ≤ k) :
    decode k data = some out :=
  decode_iff.mpr ⟨le,(project (member ok)).file⟩

theorem total {p : Source} (ok : write p m out = some data) :
    data.length = m.lower.bytes.length+8+
      min (Deflate.Training.raw (p.tokens [] out)).length
        (min (Deflate.Packed.block 64 (p.tokens [] out)).length (storeSize out.length)) := by
  obtain ⟨_,rfl⟩ := (written _).mp ok
  have eq := (pick_spec (p.valid [] out)).2
  rw [Deflate.store_size] at eq
  simp only [wrap,List.length_append,little_length,compress,eq,storeSize]
  omega

end RCompress.Gzip.Metadata
