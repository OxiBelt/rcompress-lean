import RCompress.Core.Bytes

namespace RCompress.Gzip
open Wire

structure Base where
  flags : UInt8 := 0
  time : Nat := 0
  extraFlags : UInt8 := 0
  os : UInt8 := 255
  deriving Repr, DecidableEq, BEq

def Base.Valid (b : Base) := b.flags.toNat < 32 ∧ b.time < 2^32
def Base.flag (b : Base) (i : Nat) := b.flags.toNat.testBit i

def Base.bytes (b : Base) : Bytes :=
  [31,139,8,b.flags] ++ little 4 b.time ++ [b.extraFlags,b.os]

def readBase : ByteReader Base
  | a :: b :: c :: flags :: rest => do
    if a = 31 ∧ b = 139 ∧ c = 8 ∧ flags.toNat < 32 then
      let (time,r) ← readLittle 4 rest
      match r with
      | xfl :: os :: tail => some (⟨flags,time,xfl,os⟩,tail)
      | _ => none
    else none
  | _ => none

variable {xs v rest : Bytes} {base : Base} {flag : Bool}

theorem base_iff : readBase xs = some (base,rest) ↔ base.Valid ∧ xs = base.bytes ++ rest := by
  constructor
  · intro e
    unfold readBase at e
    split at e
    next =>
      split at e
      next gate =>
        obtain ⟨rfl,rfl,rfl,bound⟩ := gate
        obtain ⟨⟨t,r⟩,got,more⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨fits,rfl⟩ := readLittle_iff.mp got
        dsimp only at more
        split at more
        · cases more
          exact ⟨⟨bound,fits⟩,by simp [Base.bytes]⟩
        · contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨⟨ok,fit⟩,rfl⟩
    have size : base.time < 2^(8*4) := fit
    simp [Base.bytes,readBase,ok,readLittle_emit size]

def extraBytes (flag : Bool) (v : Bytes) :=
  if flag then little 2 v.length ++ v else []

def Extra (flag : Bool) (v : Bytes) := if flag then v.length < 65536 else v = []

def readExtra (flag : Bool) (xs : Bytes) : Option (Bytes × Bytes) := do
  if flag then
    let (n,tail) ← readLittle 2 xs
    cut n tail
  else some ([],xs)

theorem extra_iff : readExtra flag xs = some (v,rest) ↔
    Extra flag v ∧ xs = extraBytes flag v ++ rest := by
  cases flag with
  | false => simp [readExtra,Extra,extraBytes,eq_comm]
  | true =>
    constructor
    · intro e
      simp only [readExtra,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        readLittle_iff,cut_iff] at e
      obtain ⟨n,_,⟨fit,rfl⟩,rfl,rfl⟩ := e
      exact ⟨fit,(List.append_assoc ..).symm⟩
    · rintro ⟨ok,rfl⟩
      have size : v.length < 2^(8*2) := ok
      have take := (cut_iff (bs := v ++ rest) (tail := rest)).mpr ⟨rfl,rfl⟩
      simp [readExtra,extraBytes,readLittle_emit size,take]

/-- A wire string is a zero-delimited list of Latin-1 octets.
    File system interpretation is outside the wire model. -/
def textBytes (flag : Bool) (v : Bytes) := if flag then v ++ [0] else []
def Text (flag : Bool) (v : Bytes) := if flag then 0 ∉ v else v = []

def terminated : ByteReader Bytes
  | [] => none
  | b :: bs => do
    if b = 0 then some ([],bs) else
      let (name,tail) ← terminated bs
      return (b::name,tail)

theorem terminated_iff : terminated xs = some (v,rest) ↔
    0 ∉ v ∧ xs = v ++ (0::rest) := by
  constructor
  · intro e
    induction xs generalizing v with
    | nil => contradiction
    | cons b bs ih =>
      rw [terminated] at e
      split at e
      next z => subst b;cases e;exact ⟨by simp,rfl⟩
      next nz =>
        obtain ⟨⟨ys,r⟩,got,done⟩ := Option.bind_eq_some_iff.mp e
        cases done
        obtain ⟨valid,eq⟩ := ih got
        exact ⟨by simp [Ne.symm nz,valid],by rw [eq]; rfl⟩
  · rintro ⟨ok,rfl⟩
    induction v with
    | nil => simp [terminated]
    | cons b bs ih =>
      simp at ok
      simp [terminated,Ne.symm ok.1,ih ok.2]

def readText (flag : Bool) (xs : Bytes) := if flag then terminated xs else some ([],xs)

theorem text_iff : readText flag xs = some (v,rest) ↔ Text flag v ∧ xs = textBytes flag v ++ rest := by
  cases flag
  · simp [readText,Text,textBytes,eq_comm]
  · simp [readText,Text,textBytes,terminated_iff]

/-- Interpretation of the optional extra field, separate from the
    mandatory XLEN-based skipping performed by a member reader. -/
structure Subfield where
  first : UInt8
  second : UInt8
  data : Bytes
  deriving Repr, BEq, DecidableEq

def Subfield.bytes (s : Subfield) : Bytes := [s.first,s.second] ++ little 2 s.data.length ++ s.data

def Subfield.Valid (s : Subfield) := s.second ≠ 0 ∧ s.data.length < 65536

def readSubfield : ByteReader Subfield
  | x :: y :: bs => do
    if y = 0 then none else
      let (n,r) ← readLittle 2 bs
      let (data,tail) ← cut n r
      return (⟨x,y,data⟩,tail)
  | _ => none

theorem subfield_iff {s : Subfield} :
    readSubfield xs = some (s,rest) ↔ s.Valid ∧ xs = s.bytes ++ rest := by
  constructor
  · intro e
    unfold readSubfield at e
    split at e
    next =>
      split at e
      next => contradiction
      next active =>
        obtain ⟨⟨_,_⟩,first,more⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨⟨_,_⟩,second,done⟩ := Option.bind_eq_some_iff.mp more
        obtain ⟨bound,rfl⟩ := readLittle_iff.mp first
        obtain ⟨rfl,rfl⟩ := cut_iff.mp second
        cases done
        exact ⟨⟨active,bound⟩,by simp [Subfield.bytes]⟩
    next => contradiction
  · rintro ⟨⟨active,bound⟩,rfl⟩
    have size : s.data.length < 2^(8*2) := bound
    have take := (cut_iff (bs := s.data ++ rest) (tail := rest)).mpr ⟨rfl,rfl⟩
    simp [readSubfield,Subfield.bytes,active,readLittle_emit size,take]

end RCompress.Gzip
