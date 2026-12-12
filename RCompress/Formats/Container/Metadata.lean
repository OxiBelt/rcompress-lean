import RCompress.Formats.Container.Frame

namespace RCompress.Container
open Wire ByteGrammar

inductive Role where
  | before
  | after
  | container
  deriving Repr, BEq, DecidableEq

def Kind.role : Kind → Option Role
  | .metadata | .repeated false => some .before
  | .post | .repeated true => some .after
  | .global => some .container
  | .data _ _ => none

structure MetaField where
  first : UInt8
  second : UInt8
  data : Bytes
  deriving Repr, DecidableEq, BEq

deriving instance ReflBEq, LawfulBEq for MetaField

namespace MetaField

def code (f : MetaField) := (f.first,f.second)

def isName (f : MetaField) := f.code == (105,100)
def isTime (f : MetaField) := f.code == (109,116)

def upper (b : UInt8) := 65 ≤ b.toNat ∧ b.toNat ≤ 90

/-- Custom codes are exactly two uppercase ASCII letters. UTF-8 names
    are data. Extraction to filesystem paths is outside this model. -/
def Valid (role : Role) (f : MetaField) :=
  f.data.length < 2^63 ∧
    ((upper f.first ∧ upper f.second) ∨
      (role = .before ∧
        ((f.isName = true ∧ (ByteArray.mk f.data.toArray).IsValidUTF8) ∨
          (f.isTime = true ∧ f.data.length = 8))))

instance (role : Role) (f : MetaField) : Decidable (f.Valid role) := by
  unfold Valid upper;infer_instance

def parser : ByteGrammar MetaField := do
  let x ← byte
  let y ← byte
  let payload ← blob
  return ⟨x,y,payload⟩

def put (f : MetaField) := f.first :: f.second :: blobBytes f.data

theorem accepted {f : MetaField} {xs : Bytes} :
    parser.accepts f xs ↔ ∃ a, Varint.field.accepts f.data.length a ∧
      xs = f.first::f.second::(a ++ f.data) := by
  constructor
  · rintro ⟨x,_,_,rfl,⟨y,_,_,rfl,sub,rfl⟩,rfl⟩
    obtain ⟨v,ok,rfl⟩ := bind_pure.mp sub
    obtain ⟨a,h,rfl⟩ := blob_iff.mp ok
    exact ⟨a,h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨f.first,_,_,rfl,⟨f.second,_,_,rfl,
      bind_pure.mpr ⟨_,blob_iff.mpr ⟨a,h,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem bytes {f : MetaField} {xs : Bytes} (h : parser.accepts f xs) : 3 ≤ xs.length := by
  obtain ⟨a,ok,rfl⟩ := accepted.mp h
  have := (Varint.bound ok).2.1
  simp
  omega

theorem written {role : Role} {f : MetaField} (ok : f.Valid role) : parser.accepts f f.put :=
  accepted.mpr ⟨_,Varint.accepts_put ok.1,rfl⟩

def signed (x : Nat) : Int := if x < 2^63 then (x : Int) else (x : Int) - 2^64

def unsigned (x : Int) := if x < 0 then (x + 2^64).toNat else x.toNat

def mtime (x : Int) : MetaField := ⟨109,116,little 8 (unsigned x)⟩

def micros (f : MetaField) : Option Int :=
  if f.isTime ∧ f.data.length = 8 then some (signed (value (unpack f.data))) else none

theorem time_roundtrip {x : Int} (lo : -(2^63) ≤ x) (hi : x < 2^63) :
    (mtime x).Valid .before ∧ (mtime x).micros = some x := by
  have fit : unsigned x < 2^(8*8) := by unfold unsigned;split <;> omega
  have inv : signed (unsigned x) = x := by unfold signed unsigned;split <;> split <;> omega
  have tag : (mtime x).isTime = true := rfl
  have size : (mtime x).data.length = 8 := little_length ..
  exact ⟨⟨by omega,.inr ⟨rfl,.inr ⟨tag,size⟩⟩⟩,by
    rw [micros,ite_eq_left ⟨tag,size⟩,mtime]
    simp only [unpack_little,value_low fit,inv]⟩

end MetaField

namespace Metadata

def Valid (role : Role) (fields : List MetaField) :=
  (∀ f ∈ fields, f.Valid role) ∧ fields.countP MetaField.isName ≤ 1 ∧
    fields.countP MetaField.isTime ≤ 1

instance (role : Role) (fields : List MetaField) : Decidable (Valid role fields) := by
  unfold Valid
  infer_instance

def Word (role : Role) (fields : List MetaField) (xs : Bytes) :=
  Sequence MetaField.parser fields xs ∧ Valid role fields

def put (fs : List MetaField) := fs.flatMap MetaField.put

def parse (role : Role) (xs : Bytes) : Option (List MetaField) := do
  let fields ← series MetaField.parser xs
  if Valid role fields then some fields else none

variable {role : Role} {fields : List MetaField} {xs : Bytes}

theorem parse_iff : parse role xs = some fields ↔ Word role fields xs := by
  have progress : Positive MetaField.parser :=
    fun _ _ h => Nat.lt_of_lt_of_le (by decide) (MetaField.bytes h)
  constructor
  · intro h
    obtain ⟨_,seq,sub⟩ := Option.bind_eq_some_iff.mp h
    split at sub
    next ok => cases sub;exact ⟨(series_iff progress).mp seq,ok⟩
    next => contradiction
  · rintro ⟨seq,ok⟩
    simp [parse,(series_iff progress).mpr seq,ok]

theorem size (h : Word role fields xs) : fields.length*3 ≤ xs.length :=
  h.1.minimum (fun _ _ e => MetaField.bytes e)

theorem written (h : Valid role fields) : Word role fields (put fields) :=
  ⟨Sequence.serial (fun _ mem => MetaField.written (h.1 _ mem)),h⟩

theorem roundtrip (ok : Valid role fields) : parse role (put fields) = some fields :=
  parse_iff.mpr (written ok)

end Metadata
end RCompress.Container
