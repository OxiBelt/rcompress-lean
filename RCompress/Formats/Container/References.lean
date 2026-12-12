import RCompress.Core.ByteStream
import RCompress.Core.Varint

namespace RCompress.Container
open Wire ByteGrammar

def digest : ByteGrammar Bytes := do
  let _ ← magic [3]
  take 32

theorem digest_iff {d raw : Bytes} : digest.accepts d raw ↔ d.length = 32 ∧ raw = 3 :: d := by
  constructor
  · rintro ⟨⟨⟩,a,b,kind,⟨size,rfl⟩,rfl⟩
    rw [tag_iff.mp kind]
    exact ⟨size,rfl⟩
  · rintro ⟨size,rfl⟩; exact compose (magic_accept [3]) ⟨size,rfl⟩

inductive Source where
  | resource (offset : Nat)
  | chunk (offset : Nat)
  | hash (name : Bytes)
  deriving Repr, BEq, DecidableEq

namespace Source

def tag : Source → Nat
  | .resource _ => 0
  | .chunk _ => 1
  | .hash _ => 2

def Valid : Source → Prop
  | .resource p | .chunk p => p < 2^63
  | .hash xs => xs.length = 32

def put : Source → Bytes
  | .resource p | .chunk p => Varint.put p
  | .hash xs => 3::xs

def parser (code : Nat) : ByteGrammar Source :=
  if code = 0 then do return .resource (← Varint.field)
  else if code = 1 then do return .chunk (← Varint.field)
  else if code = 2 then do return .hash (← digest)
  else reject

theorem valid {s : Source} {tag : Nat} {bs : Bytes} (h : (parser tag).accepts s bs) :
    s.Valid ∧ s.tag = tag := by
  unfold parser at h
  split at h
  next eq =>
    obtain ⟨_,p,rfl⟩ := bind_pure.mp h
    exact ⟨(Varint.bound p).1,eq.symm⟩
  split at h
  next eq =>
    obtain ⟨_,p,rfl⟩ := bind_pure.mp h
    exact ⟨(Varint.bound p).1,eq.symm⟩
  split at h
  next eq =>
    obtain ⟨_,p,rfl⟩ := bind_pure.mp h
    exact ⟨(digest_iff.mp p).1,eq.symm⟩
  next => contradiction

theorem written {s : Source} (ok : s.Valid) : (parser s.tag).accepts s s.put := by
  cases s with
  | resource p | chunk p => exact bind_pure.mpr ⟨p,Varint.accepts_put ok,rfl⟩
  | hash d => exact bind_pure.mpr ⟨d,digest_iff.mpr ⟨ok,rfl⟩,rfl⟩

end Source

structure Ref where
  serialized : Bool
  source : Source
  deriving Repr, BEq, DecidableEq

namespace Ref

def flags (v : Ref) := 4*v.serialized.toNat + v.source.tag

def put (v : Ref) := UInt8.ofNat v.flags :: v.source.put

def parser : ByteGrammar Ref := do
  let f ← u8
  if f < 8 then
    let source ← Source.parser (f%4)
    return ⟨decide (4 ≤ f),source⟩
  else reject

theorem valid {v : Ref} {bs : Bytes} (read : parser.accepts v bs) :
    v.source.Valid ∧ bs.head? = some (UInt8.ofNat v.flags) := by
  obtain ⟨f,_,_,⟨_,rfl⟩,sub,rfl⟩ := read
  dsimp only at sub
  split at sub
  next hi =>
    obtain ⟨s,p,rfl⟩ := bind_pure.mp sub
    obtain ⟨ok,code⟩ := Source.valid p
    refine ⟨ok,?_⟩
    have eq : 4*(decide (4 ≤ f)).toNat + s.tag = f := by
      by_cases small : 4 ≤ f <;> simp [small] <;> omega
    rw [flags,eq]
    rfl
  next => contradiction

theorem written {v : Ref} (ok : v.source.Valid) : parser.accepts v v.put := by
  have limit : v.source.tag < 3 := by cases v.source <;> simp [Source.tag]
  have small : v.flags < 8 := by unfold flags;cases v.serialized <;> simp <;> omega
  have code : v.flags%4 = v.source.tag := by unfold flags;omega
  have serial : decide (4 ≤ v.flags) = v.serialized := by
    unfold flags;cases v.serialized <;> simp <;> omega
  refine ⟨v.flags,_,_,u8_put (by omega),?_,rfl⟩
  simp only [small,↓reduceIte,code,serial]
  exact bind_pure.mpr ⟨_,Source.written ok,rfl⟩

end Ref
end RCompress.Container
