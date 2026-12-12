import RCompress.Formats.Container.Codec

namespace RCompress.Container
open Wire ByteGrammar

inductive Part where
  | whole
  | first
  | middle
  | last
  deriving Repr, BEq, DecidableEq

namespace Part

def code : Part → Nat
  | .whole => 2
  | .first => 3
  | .middle => 4
  | .last => 5

def hidden (p : Part) := p = .whole ∨ p = .first
def hashed (p : Part) := p = .whole ∨ p = .last

instance (p : Part) : Decidable p.hidden := by unfold hidden;infer_instance
instance (p : Part) : Decidable p.hashed := by unfold hashed;infer_instance

end Part

structure Flags where
  hidden : Bool
  checksum : Option Bytes
  deriving Repr, BEq, DecidableEq

namespace Flags

def Valid (p : Part) (f : Flags) :=
  (f.hidden = true → p.hidden) ∧
  (∀ h, f.checksum = some h → p.hashed ∧ h.length = 32)

def bits (f : Flags) := f.hidden.toNat + 2*f.checksum.isSome.toNat

def put (f : Flags) := UInt8.ofNat f.bits ::
  match f.checksum with
  | none => []
  | some d => 3 :: d

def parser (p : Part) : ByteGrammar Flags := do
  let b ← u8
  if b < 4 ∧ (b%2 = 1 → p.hidden) ∧ (2 ≤ b → p.hashed) then
    if 2 ≤ b then
      let d ← digest
      return ⟨decide (b%2 = 1),some d⟩
    else return ⟨decide (b%2 = 1),none⟩
  else reject

theorem canonical (p : Part) : Canonical (parser p) (Valid p) put := by
  intro f xs
  rw [parser,bind_iff]
  constructor
  · rintro ⟨b,_,_,⟨_,rfl⟩,sub,rfl⟩
    split at sub
    next mask =>
      split at sub
      next has =>
        obtain ⟨_,raw,rfl⟩ := bind_pure.mp sub
        obtain ⟨len,rfl⟩ := digest_iff.mp raw
        have eq : (decide (b%2=1)).toNat + 2*1 = b := by
          by_cases z : b%2 = 1 <;> simp [z] <;> omega
        refine ⟨⟨fun hit => mask.2.1 (of_decide_eq_true hit),?_⟩,?_⟩
        · rintro d h; cases h; exact ⟨mask.2.2 has,len⟩
        · simp only [put,bits,Option.isSome_some,Bool.toNat_true,eq];rfl
      next no =>
        obtain ⟨rfl,rfl⟩ := sub
        have eq : (decide (b%2=1)).toNat + 2*0 = b := by
          by_cases z : b%2 = 1 <;> simp [z] <;> omega
        refine ⟨⟨fun hit => mask.2.1 (of_decide_eq_true hit),by simp⟩,?_⟩
        simp only [put,bits,Option.isSome_none,Bool.toNat_false,eq];rfl
    next => contradiction
  · rintro ⟨⟨hidden,hashed⟩,rfl⟩
    rcases f with ⟨h,c⟩
    cases c with
    | none =>
      cases h with
      | false =>
        exact ⟨_,_,[],u8_put (by decide : 0 < 256),by simp,rfl⟩
      | true =>
        have flag := hidden rfl
        exact ⟨_,_,[],u8_put (by decide : 1 < 256),by simp [flag],rfl⟩
    | some c =>
      obtain ⟨flag,len⟩ := hashed c rfl
      have raw := (digest_iff (d := c)).mpr ⟨len,rfl⟩
      cases h with
      | false =>
        refine ⟨_,_,_,u8_put (by decide : 2 < 256),?_,rfl⟩
        simp only [show 2 < 4 by decide,show ¬2%2 = 1 by decide,false_implies,
          Nat.le_refl,flag,implies_true,true_and,↓reduceIte,decide_false]
        exact bind_pure.mpr ⟨_,raw,rfl⟩
      | true =>
        have h := hidden rfl
        refine ⟨_,_,_,u8_put (by decide : 3 < 256),?_,rfl⟩
        simp [flag,h]
        exact bind_pure.mpr ⟨_,raw,rfl⟩

end Flags

inductive Kind where
  | metadata
  | data (part : Part) (flags : Flags)
  | post
  | global
  | repeated (footer : Bool)
  deriving Repr, BEq, DecidableEq

namespace Kind

def code : Kind → Nat
  | .metadata => 1
  | .data p _ => p.code
  | .post => 6
  | .global => 7
  | .repeated _ => 8

def Valid : Kind → Prop
  | .data p f => f.Valid p
  | _ => True

def extra : Kind → Bytes
  | .data _ f => f.put
  | .repeated footer => [if footer then 6 else 1]
  | _ => []

def dataParser (p : Part) : ByteGrammar Kind := do
  return .data p (← Flags.parser p)

def echo : ByteGrammar Kind := do
  let b ← u8
  if b = 1 then return .repeated false
  if b = 6 then return .repeated true
  reject

def parser : Nat → ByteGrammar Kind
  | 1 => pure .metadata
  | 2 => dataParser .whole
  | 3 => dataParser .first
  | 4 => dataParser .middle
  | 5 => dataParser .last
  | 6 => pure .post
  | 7 => pure .global
  | 8 => echo
  | _ => reject

theorem valid {tag : Nat} {k : Kind} {xs : Bytes} (h : (parser tag).accepts k xs) :
    k.Valid ∧ k.code = tag ∧ xs = k.extra := by
  unfold parser at h
  split at h
  · obtain ⟨rfl,rfl⟩ := h;exact ⟨trivial,rfl,rfl⟩
  · obtain ⟨_,ok,rfl⟩ := bind_pure.mp h
    exact ⟨((Flags.canonical _ ..).mp ok).1,rfl,((Flags.canonical _ ..).mp ok).2⟩
  · obtain ⟨_,ok,rfl⟩ := bind_pure.mp h
    exact ⟨((Flags.canonical _ ..).mp ok).1,rfl,((Flags.canonical _ ..).mp ok).2⟩
  · obtain ⟨_,ok,rfl⟩ := bind_pure.mp h
    exact ⟨((Flags.canonical _ ..).mp ok).1,rfl,((Flags.canonical _ ..).mp ok).2⟩
  · obtain ⟨_,ok,rfl⟩ := bind_pure.mp h
    exact ⟨((Flags.canonical _ ..).mp ok).1,rfl,((Flags.canonical _ ..).mp ok).2⟩
  · obtain ⟨rfl,rfl⟩ := h;exact ⟨trivial,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := h;exact ⟨trivial,rfl,rfl⟩
  · obtain ⟨b,_,_,⟨_,rfl⟩,rest,rfl⟩ := h
    dsimp only at rest
    split at rest
    next e => subst b;obtain ⟨rfl,rfl⟩ := rest;exact ⟨trivial,rfl,rfl⟩
    split at rest
    next e => subst b;obtain ⟨rfl,rfl⟩ := rest;exact ⟨trivial,rfl,rfl⟩
    next => contradiction
  · contradiction

theorem written {k : Kind} (ok : k.Valid) : (parser k.code).accepts k k.extra := by
  cases k with
  | metadata | post | global => exact pure_ok _
  | data p f =>
    have h := (Flags.canonical p f _).mpr ⟨ok,rfl⟩
    cases p <;> exact bind_pure.mpr ⟨_,h,rfl⟩
  | repeated b =>
    cases b
    · exact finish (u8_put (by decide : 1 < 256)) (pure_ok _)
    · exact finish (u8_put (by decide : 6 < 256)) (pure_ok _)

theorem range (k : Kind) : 1 ≤ k.code ∧ k.code ≤ 8 := by
  cases k with
  | data p f => cases p <;> simp [code,Part.code]
  | _ => simp [code]

end Kind

structure Header where
  kind : Kind
  codec : Codec
  deriving Repr, BEq, DecidableEq

def Header.Valid (h : Header) := h.kind.Valid ∧ h.codec.Valid

def Header.put (h : Header) :=
  UInt8.ofNat h.kind.code :: (h.codec.put ++ h.kind.extra)

def Header.parser : ByteGrammar Header := do
  let tag ← u8
  let codec ← Codec.parser
  let kind ← Kind.parser tag
  return ⟨kind,codec⟩

theorem Header.valid {h : Header} {bs : Bytes} (ok : parser.accepts h bs) :
    h.Valid ∧ bs.head? = some (UInt8.ofNat h.kind.code) ∧ 2 ≤ bs.length := by
  obtain ⟨_,_,_,⟨_,rfl⟩,⟨_,_,_,code,sub,rfl⟩,rfl⟩ := ok
  obtain ⟨_,kind,rfl⟩ := bind_pure.mp sub
  obtain ⟨legal,rfl,_⟩ := Kind.valid kind
  obtain ⟨c,pos⟩ := Codec.valid code
  exact ⟨⟨legal,c⟩,rfl,by simp;omega⟩

theorem Header.written {h : Header} (ok : h.Valid) : parser.accepts h h.put := by
  have bound := h.kind.range
  have tiny : h.kind.code < 256 := by omega
  exact compose (u8_put tiny)
    (compose (Codec.written ok.2) (bind_pure.mpr ⟨_,Kind.written ok.1,rfl⟩))

end RCompress.Container
