import RCompress.Formats.Shared.Recipes

namespace RCompress.Shared
open Wire ByteGrammar

structure Binding where
  word : UInt8
  ops : UInt8
  deriving BEq, Repr, DecidableEq

def Binding.parser : ByteGrammar Binding := do
  let w ← byte
  let t ← byte
  return ⟨w,t⟩

def Binding.put (b : Binding) := [b.word,b.ops]

theorem Binding.canonical : Canonical Binding.parser (fun _ => True) Binding.put := by
  intro v xs
  constructor
  · rintro ⟨a,_,_,rfl,sub,rfl⟩
    obtain ⟨b,rfl,rfl⟩ := bind_pure.mp sub
    exact ⟨trivial,rfl⟩
  · rintro ⟨_,rfl⟩
    exact ⟨v.word,_,_,rfl,bind_pure.mpr ⟨v.ops,rfl,rfl⟩,rfl⟩

def Binding.Valid (w t : Nat) (b : Binding) := b.word.toNat ≤ w ∧ b.ops.toNat ≤ t

instance (w t : Nat) (b : Binding) : Decidable (Binding.Valid w t b) := by
  unfold Binding.Valid
  infer_instance

structure Bindings where
  pairs : List Binding
  contexts : Option Bytes
  deriving BEq, Repr, DecidableEq

namespace Bindings

def standard : Bindings := ⟨[⟨0,0⟩],none⟩

def legal (count : Nat) (choices : Option Bytes) := match choices with
  | none => True
  | some xs => xs.length = 64 ∧ ∀ b ∈ xs, b.toNat < count

instance (count : Nat) (choices : Option Bytes) : Decidable (legal count choices) := by
  unfold legal;split <;> infer_instance

def context (count : Nat) : ByteGrammar (Option Bytes) := do
  let code ← u8
  if code = 0 then return none
  if code = 1 then
    let xs ← take 64
    if ∀ x ∈ xs, x.toNat < count then return some xs
    else reject
  else reject

def contextBytes : Option Bytes → Bytes
  | none => [0]
  | some xs => 1 :: xs

theorem context_ok (k : Nat) : Canonical (context k) (legal k) contextBytes := by
  intro v bs
  rw [context,bind_iff]
  constructor
  · rintro ⟨n,_,_,⟨_,rfl⟩,more,rfl⟩
    split at more
    next zero => subst n;obtain ⟨rfl,rfl⟩ := more;exact ⟨trivial,rfl⟩
    split at more
    next one =>
      subst n
      obtain ⟨x,_,_,⟨size,rfl⟩,tail,rfl⟩ := more
      try dsimp only at tail
      split at tail
      next fit =>
        obtain ⟨rfl,rfl⟩ := tail
        rw [List.append_nil]
        exact ⟨⟨size,fit⟩,rfl⟩
      next => contradiction
    next => contradiction
  · rintro ⟨ok,rfl⟩
    cases v with
    | none => exact finish (u8_put (by decide : 0 < 256)) (pure_ok _)
    | some xs =>
      obtain ⟨size,fit⟩ := ok
      refine ⟨_,_,xs,u8_put (by decide : 1 < 256),?_,rfl⟩
      simp only [show ¬(1:Nat) = 0 by decide,↓reduceIte,bind_iff]
      refine ⟨xs,xs,[],⟨size,rfl⟩,?_,(List.append_nil xs).symm⟩
      rw [ite_eq_left fit]
      exact pure_ok _

def present (w t : Nat) (bs : Bindings) :=
  0 < bs.pairs.length ∧ bs.pairs.length ≤ 64 ∧
  (∀ pair ∈ bs.pairs, Binding.Valid w t pair) ∧ legal bs.pairs.length bs.contexts

def Valid (w t : Nat) (bs : Bindings) :=
  if w+t = 0 then bs = standard else present w t bs

def body (w t : Nat) : ByteGrammar Bindings := do
  let pairs ← counted Binding.parser 64
  if 0 < pairs.length ∧ (∀ b ∈ pairs, Binding.Valid w t b) then
    let choices ← context pairs.length
    return ⟨pairs,choices⟩
  else reject

def bytes (bs : Bindings) := putList Binding.put bs.pairs ++ contextBytes bs.contexts

theorem body_ok (w t : Nat) : Canonical (body w t) (present w t) bytes := by
  intro bs xs
  rw [body,bind_iff]
  have pairList := Binding.canonical.count (by decide : 64 < 256)
  constructor
  · rintro ⟨ps,_,_,list,check,rfl⟩
    obtain ⟨⟨le,_⟩,rfl⟩ := (pairList ..).mp list
    split at check
    next gate =>
      obtain ⟨ctx,valid,rfl⟩ := bind_pure.mp check
      obtain ⟨good,rfl⟩ := (context_ok _ ..).mp valid
      exact ⟨⟨gate.1,le,gate.2,good⟩,rfl⟩
    next => contradiction
  · rintro ⟨⟨lo,hi,valid,legal⟩,rfl⟩
    have p := (pairList bs.pairs _).mpr ⟨⟨hi,by simp⟩,rfl⟩
    have c := (context_ok bs.pairs.length bs.contexts _).mpr ⟨legal,rfl⟩
    refine ⟨_,_,_,p,?_,rfl⟩
    rw [ite_eq_left (And.intro lo valid)]
    exact bind_pure.mpr ⟨_,c,rfl⟩

def parser (w t : Nat) := if w+t = 0 then pure standard else body w t

def put (w t : Nat) (bs : Bindings) := if w+t = 0 then [] else bs.bytes

theorem canonical (w t : Nat) : Canonical (parser w t) (Valid w t) (put w t) := by
  intro bs xs
  by_cases no : w+t = 0
  · simp [parser,Valid,put,no]
  · simp only [parser,Valid,put,no,↓reduceIte]
    exact body_ok w t bs xs

theorem resolved {w t : Nat} {bs : Bindings} (ok : Valid w t bs) : present w t bs := by
  unfold Valid at ok
  split at ok
  · subst bs
    simp [present,standard,legal,Binding.Valid]
  · exact ok

end Bindings
end RCompress.Shared
