import RCompress.Formats.Container.Header

namespace RCompress.Container
open Wire ByteGrammar

def blob : ByteGrammar Bytes := Varint.field >>= take
def blobBytes (xs : Bytes) := Varint.put xs.length ++ xs

theorem blob_iff {raw v : Bytes} :
    blob.accepts v raw ↔ ∃ a, Varint.field.accepts v.length a ∧ raw = a ++ v := by
  constructor
  · rintro ⟨_,a,_,h,⟨rfl,rfl⟩,rfl⟩
    exact ⟨_,h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact compose h (put_bytes _)

theorem blob_valid {raw v : Bytes} (h : blob.accepts v raw) :
    v.length < 2^63 ∧ 0 < raw.length := by
  obtain ⟨a,vh,rfl⟩ := blob_iff.mp h
  have len := (Varint.bound vh)
  exact ⟨len.1,by rw [List.length_append];omega⟩

theorem blob_put {v : Bytes} (ok : v.length < 2^63) : blob.accepts v (blobBytes v) :=
  blob_iff.mpr ⟨_,Varint.accepts_put ok,rfl⟩

structure Entry where
  ptr : Nat
  head : Bytes
  deriving Repr, BEq, DecidableEq

namespace Entry

def Valid (e : Entry) := e.ptr < 2^63 ∧ e.head.length < 2^63
def put (e : Entry) := Varint.put e.ptr ++ blobBytes e.head

def parser : ByteGrammar Entry := do
  let ptr ← Varint.field
  let header ← blob
  return ⟨ptr,header⟩

theorem valid {e : Entry} {bs : Bytes} (ok : parser.accepts e bs) :
    e.Valid ∧ 2 ≤ bs.length := by
  obtain ⟨_,_,_,h,sub,rfl⟩ := ok
  obtain ⟨_,v,rfl⟩ := bind_pure.mp sub
  have length := Varint.bound h
  have bytes := blob_valid v
  exact ⟨⟨length.1,bytes.1⟩,by rw [List.length_append];omega⟩

theorem positive : Positive parser := fun _ _ ok =>
  Nat.lt_of_lt_of_le (by decide) (valid ok).2

theorem written {e : Entry} (ok : e.Valid) : parser.accepts e e.put :=
  compose (Varint.accepts_put ok.1) (bind_pure.mpr ⟨_,blob_put ok.2,rfl⟩)

end Entry

structure Directory where
  repeated : Nat
  entries : List Entry
  deriving Repr, BEq, DecidableEq

namespace Directory

def Valid (d : Directory) := d.repeated < 2^63 ∧ ∀ e ∈ d.entries, e.Valid

def put (d : Directory) := Varint.put d.repeated ++ d.entries.flatMap Entry.put

def Word (d : Directory) (bs : Bytes) :=
  ∃ a b, Varint.field.accepts d.repeated a ∧ Sequence Entry.parser d.entries b ∧ bs = a ++ b

def parse (xs : Bytes) : Option Directory := do
  let (ptr,_,r) ← Varint.field.run xs
  let entries ← series Entry.parser r
  return ⟨ptr,entries⟩

variable {d : Directory} {xs : Bytes}

theorem parse_iff : parse xs = some d ↔ Word d xs := by
  constructor
  · intro e
    obtain ⟨⟨_,_,_⟩,h,more⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,seq,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨_,ok,_,rfl⟩ := run_iff.mp h
    exact ⟨_,_,ok,(series_iff Entry.positive).mp seq,rfl⟩
  · rintro ⟨a,b,h,seq,rfl⟩
    simp only [parse,emit h,Option.bind_eq_bind,Option.bind_some,
      (series_iff Entry.positive).mpr seq,Option.pure_def]

theorem Word.valid (h : Word d xs) : d.Valid ∧ 1 + 2*d.entries.length ≤ xs.length := by
  obtain ⟨a,b,ptr,seq,rfl⟩ := h
  have bound := Varint.bound ptr
  have count := seq.minimum (n := 2) (fun _ _ ok => (Entry.valid ok).2)
  have all {es : List Entry} {bs : Bytes} (ok : Sequence Entry.parser es bs) :
      ∀ e ∈ es, e.Valid := by
    induction ok with
    | nil => simp
    | cons first _ ih => exact List.forall_mem_cons.mpr ⟨(Entry.valid first).1,ih⟩
  exact ⟨⟨bound.1,all seq⟩,by rw [List.length_append];omega⟩

theorem written (ok : d.Valid) : Word d d.put :=
  ⟨_,_,Varint.accepts_put ok.1,Sequence.serial (put := Entry.put)
    (fun _ mem => Entry.written (ok.2 _ mem)),rfl⟩

theorem roundtrip (ok : d.Valid) : parse d.put = some d := parse_iff.mpr (written ok)

end Directory

structure Footer where
  size : Nat
  directory : Nat
  deriving Repr, BEq, DecidableEq

namespace Footer

def Valid (f : Footer) := f.size < 2^63 ∧ f.directory < 2^63

def put (f : Footer) := (Varint.put f.size).reverse ++ (Varint.put f.directory).reverse

def Word (f : Footer) (xs : Bytes) :=
  ∃ a b, Varint.field.accepts f.size a ∧ Varint.field.accepts f.directory b ∧
    xs = a.reverse ++ b.reverse

def parse (xs : Bytes) : Option Footer := do
  let (r,d) ← Varint.reverseRead xs
  let size ← Varint.field.all r.reverse
  return ⟨size,d⟩

variable {f : Footer} {xs : Bytes}

theorem parse_iff : parse xs = some f ↔ Word f xs := by
  constructor
  · intro got
    obtain ⟨⟨r,_⟩,ptr,sub⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨_,sz,eq⟩ := Option.bind_eq_some_iff.mp sub
    cases eq
    obtain ⟨b,second,rfl⟩ := Varint.reverse_iff.mp ptr
    exact ⟨_,_,all_iff.mp sz,second,by simp⟩
  · rintro ⟨a,b,first,second,rfl⟩
    have ptr : Varint.reverseRead (a.reverse ++ b.reverse) = some (a.reverse,f.directory) :=
      Varint.reverse_iff.mpr ⟨_,second,rfl⟩
    simp [parse,ptr,all_iff.mpr first]

theorem Word.valid (h : Word f xs) : f.Valid ∧ 2 ≤ xs.length ∧ xs.length ≤ 18 := by
  obtain ⟨_,_,first,second,rfl⟩ := h
  have sz := Varint.bound first
  have pt := Varint.bound second
  exact ⟨⟨sz.1,pt.1⟩,by simp;omega,by simp;omega⟩

theorem written (ok : f.Valid) : Word f f.put :=
  ⟨_,_,Varint.accepts_put ok.1,Varint.accepts_put ok.2,rfl⟩

theorem roundtrip (ok : f.Valid) : parse f.put = some f := parse_iff.mpr (written ok)

end Footer
end RCompress.Container
