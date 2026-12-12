import RCompress.Formats.Container.References

namespace RCompress.Container
open Wire ByteGrammar

def limits (rs : List Ref) :=
  rs.countP Ref.serialized ≤ 1 ∧ rs.countP (fun r => !r.serialized) ≤ 15

instance (rs : List Ref) : Decidable (limits rs) := by unfold limits;infer_instance

def References (rs : List Ref) := limits rs ∧ ∀ r ∈ rs, r.source.Valid

theorem ref_bound {rs : List Ref} (ok : limits rs) : rs.length ≤ 16 := by
  have count : rs.countP Ref.serialized + rs.countP (fun r => !r.serialized) = rs.length := by
    clear ok
    induction rs with
    | nil => rfl
    | cons a rs ih =>
      rw [List.countP_cons,List.countP_cons,List.length_cons]
      cases a.serialized <;> simp <;> omega
  unfold limits at ok
  omega

def references : ByteGrammar (List Ref) := do
  let rs ← counted Ref.parser 16
  if limits rs then return rs else reject

theorem refs_valid {rs : List Ref} {bs : Bytes} (h : references.accepts rs bs) :
    References rs := by
  obtain ⟨a,_,_,list,sub,rfl⟩ := h
  dsimp only at sub
  split at sub
  next limit =>
    obtain ⟨rfl,rfl⟩ := sub
    obtain ⟨size,hi,_,seq,eq⟩ := counted_iff.mp list
    refine ⟨limit,?_⟩
    clear limit list size hi eq
    induction seq with
    | nil => simp
    | cons first _ ih =>
      rw [List.forall_mem_cons]
      exact ⟨(Ref.valid first).1,ih⟩
  next => contradiction

theorem refs_put {rs : List Ref} (ok : References rs) :
    references.accepts rs (putList Ref.put rs) := by
  have le := ref_bound ok.1
  have list : (counted Ref.parser 16).accepts rs (putList Ref.put rs) :=
    counted_iff.mpr ⟨le,by omega,_,Sequence.serial (put := Ref.put)
      (fun r mem => Ref.written (ok.2 r mem)),rfl⟩
  rw [references]
  apply finish list
  rw [ite_eq_left ok.1]
  exact pure_ok _

inductive Codec where
  | raw
  | keep (size : Nat)
  | br (size : Nat)
  | shared (size : Nat) (dictionaries : List Ref)
  deriving Repr, BEq, DecidableEq

namespace Codec

def count : Codec → Option Nat
  | .raw => none
  | .keep k | .br k | .shared k _ => some k

def refs : Codec → List Ref
  | .shared _ rs => rs
  | _ => []

def Valid : Codec → Prop
  | .raw => True
  | .keep k | .br k => k < 2^63
  | .shared k rs => k < 2^63 ∧ References rs

def body (c : Nat) : ByteGrammar Codec :=
  if c = 0 then pure .raw
  else if c = 1 then do return .keep (← Varint.field)
  else if c = 2 then do return .br (← Varint.field)
  else if c = 3 then do
    let k ← Varint.field
    let rs ← references
    return .shared k rs
  else reject

def parser : ByteGrammar Codec := u8 >>= body

def put : Codec → Bytes
  | .raw => [0]
  | .keep k => 1 :: Varint.put k
  | .br k => 2 :: Varint.put k
  | .shared k rs => 3 :: (Varint.put k ++ putList Ref.put rs)

theorem valid {c : Codec} {bs : Bytes} (h : parser.accepts c bs) :
    c.Valid ∧ 0 < bs.length := by
  obtain ⟨tag,_,data,⟨_,rfl⟩,sub,rfl⟩ := h
  refine ⟨?_,by simp⟩
  unfold body at sub
  split at sub
  · obtain ⟨rfl,_⟩ := sub;trivial
  split at sub
  · obtain ⟨_,ok,rfl⟩ := bind_pure.mp sub;exact (Varint.bound ok).1
  split at sub
  · obtain ⟨_,ok,rfl⟩ := bind_pure.mp sub;exact (Varint.bound ok).1
  split at sub
  · obtain ⟨_,_,_,ok,more,_⟩ := sub
    obtain ⟨_,rs,rfl⟩ := bind_pure.mp more
    exact ⟨(Varint.bound ok).1,refs_valid rs⟩
  · contradiction

theorem written {c : Codec} (ok : c.Valid) : parser.accepts c c.put := by
  cases c with
  | raw => exact finish (u8_put (by decide : 0 < 256)) (pure_ok _)
  | keep k =>
    exact compose (u8_put (by decide : 1 < 256))
      (bind_pure.mpr ⟨k,Varint.accepts_put ok,rfl⟩)
  | br k =>
    exact compose (u8_put (by decide : 2 < 256))
      (bind_pure.mpr ⟨k,Varint.accepts_put ok,rfl⟩)
  | shared k rs =>
    exact compose (u8_put (by decide : 3 < 256))
      (compose (Varint.accepts_put ok.1) (bind_pure.mpr ⟨_,refs_put ok.2,rfl⟩))

end Codec
end RCompress.Container
