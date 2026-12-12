import RCompress.Formats.Gzip.Fields
import RCompress.Algorithms.CRCLanes

namespace RCompress.Gzip
open Wire

structure Header where
  base : Base := {}
  extra : Bytes := []
  name : Bytes := []
  comment : Bytes := []
  deriving Repr, BEq, DecidableEq

def Header.Valid (h : Header) :=
  h.base.Valid ∧ Extra (h.base.flag 2) h.extra ∧
    Text (h.base.flag 3) h.name ∧ Text (h.base.flag 4) h.comment

def Header.core (h : Header) :=
  h.base.bytes ++ extraBytes (h.base.flag 2) h.extra ++
    textBytes (h.base.flag 3) h.name ++ textBytes (h.base.flag 4) h.comment

def Header.trailer (h : Header) :=
  if h.base.flag 1 then little 2 (CRC.digest4 h.core % 65536) else []

def Header.bytes (h : Header) := h.core ++ h.trailer

def HeaderSpec (h : Header) (xs : Bytes) : Prop :=
  h.Valid ∧ ∃ f, (if h.base.flag 1 then LEField 2 (CRC.digest h.core % 65536) f else f = []) ∧
    xs = h.core ++ f

def readCore (xs : Bytes) : Option (Header × Bytes) := do
  let (b,r) ← readBase xs
  let (extra,r) ← readExtra (b.flag 2) r
  let (name,r) ← readText (b.flag 3) r
  let (comment,r) ← readText (b.flag 4) r
  return (⟨b,extra,name,comment⟩,r)

def readHeader (xs : Bytes) : Option (Header × Bytes) := do
  let (h,r) ← readCore xs
  if h.base.flag 1 then
    let (sum,tail) ← readLittle 2 r
    if sum = CRC.digest4 h.core % 65536 then some (h,tail) else none
  else some (h,r)

variable {h : Header} {xs rest : Bytes}

theorem core_iff : readCore xs = some (h,rest) ↔ h.Valid ∧ xs = h.core ++ rest := by
  constructor
  · intro e
    simp only [readCore, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      base_iff,extra_iff,text_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨_,_,⟨ok,rfl⟩,_,_,⟨extra,rfl⟩,_,_,⟨name,rfl⟩,_,_,⟨comment,rfl⟩,rfl,rfl⟩ := e
    exact ⟨⟨ok,extra,name,comment⟩,by simp [Header.core]⟩
  · rintro ⟨⟨base,extra,name,comment⟩,rfl⟩
    simp only [readCore, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      base_iff,extra_iff,text_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Header.core,
      List.append_assoc]
    exact ⟨_,_,⟨base,rfl⟩,_,_,⟨extra,rfl⟩,_,_,⟨name,rfl⟩,_,_,⟨comment,rfl⟩,rfl,rfl⟩

theorem header_shape : HeaderSpec h xs ↔ h.Valid ∧ xs = h.bytes := by
  have fits : CRC.digest h.core % 65536 < 2^(8*2) := Nat.mod_lt _ (by decide)
  unfold HeaderSpec Header.bytes Header.trailer
  rw [CRC.digest4_eq]
  split <;> simp [leField_iff,fits]

theorem read_iff : readHeader xs = some (h,rest) ↔ h.Valid ∧ xs = h.bytes ++ rest := by
  constructor
  · intro e
    obtain ⟨⟨b,r⟩,core,more⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨valid,rfl⟩ := core_iff.mp core
    dsimp only at more
    split at more
    next on =>
      obtain ⟨⟨sum,t⟩,read,done⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨_,rfl⟩ := readLittle_iff.mp read
      dsimp only at done
      split at done
      next good =>
        cases done
        subst sum
        exact ⟨valid,by simp [Header.bytes,Header.trailer,on]⟩
      next => contradiction
    next off =>
      cases more
      exact ⟨valid,by simp [Header.bytes,Header.trailer,off]⟩
  · rintro ⟨ok,rfl⟩
    have payload := (core_iff (xs := h.core ++ (h.trailer ++ rest))
      (rest := h.trailer ++ rest)).mpr ⟨ok,rfl⟩
    have fits : CRC.digest4 h.core % 65536 < 2^(8*2) := Nat.mod_lt _ (by decide)
    rw [Header.bytes,List.append_assoc,readHeader,payload]
    cases flag : h.base.flag 1 <;> simp [Header.trailer,flag,readLittle_emit fits]

theorem header_min (h : Header) : 10 ≤ h.bytes.length := by
  simp only [Header.bytes,Header.core,Base.bytes,List.length_append,
    List.length_cons,List.length_nil,little_length]
  omega

theorem default_valid : ({} : Header).Valid := by
  unfold Header.Valid Base.Valid Extra Text
  decide +kernel

end RCompress.Gzip
