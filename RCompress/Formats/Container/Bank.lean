import RCompress.Formats.Container.Layout
import RCompress.Formats.Container.Checksum
import RCompress.Core.Related

namespace RCompress.Container

/-- The hash resolver is a pure lookup into a caller-provided set of
    already available bytes. It cannot follow new container pointers. -/
structure Policy where
  profile : Profile := {}
  key : HashKey := none
  external : Bytes → Option Bytes := fun _ => none
  reversePrefixes : Bool := false
  forbidSingleSerialized : Bool := false
  deriving Inhabited

structure Content where
  offset : Nat
  header : Header
  plain : Bytes
  deriving Repr, BEq, DecidableEq

structure Resource where
  start : Nat
  stop : Nat
  hidden : Bool
  plain : Bytes
  deriving Repr, BEq, DecidableEq

/-- Newest first. Only completed resources are eligible for full
    references. Individual chunks need not form a complete resource. -/
structure Bank where
  chunks : List Content := []
  resources : List Resource := []
  deriving Repr, BEq, DecidableEq, Inhabited

def Kind.repeatOnly : Kind → Bool
  | .repeated _ => true
  | _ => false

def Kind.fragment : Kind → Bool
  | .data .whole _ => false
  | .data _ _ => true
  | _ => false

/-- The high-level reference rule is independent of list search.
    When presented with ill-formed duplicate addresses, the first
    occurrence wins. Frame uniqueness rules out duplicates on the wire. -/
def At {α : Type} (f : α → Nat) (p : Nat) (xs : List α) (x : α) :=
  f x = p ∧ ∃ a b, xs = a ++ x::b ∧ ∀ y ∈ a, f y ≠ p

theorem at_iff {α : Type} {f : α → Nat} {p : Nat} {xs : List α} {x : α} :
    xs.find? (fun a => f a == p) = some x ↔ At f p xs x := by
  simp [List.find?_eq_some_iff_append,At]

theorem At.unique {α : Type} {f : α → Nat} {p : Nat} {xs : List α} {x y : α}
    (a : At f p xs x) (b : At f p xs y) : x = y :=
  Option.some.inj ((at_iff.mpr a).symm.trans (at_iff.mpr b))

def Accessible (p : Policy) (consumer : Kind) (serialized : Bool) (source : Kind) :=
  (consumer.repeatOnly = true → source.repeatOnly = true) ∧
  (serialized = true → p.forbidSingleSerialized = false ∧ source.fragment = false)

instance (p : Policy) (a : Kind) (s : Bool) (b : Kind) :
    Decidable (Accessible p a s b) := by unfold Accessible;infer_instance

inductive Reference (p : Policy) (b : Bank) (consumer : Kind) (here : Nat) : Ref → Bytes → Prop where
  | resource {ptr s r} : consumer.repeatOnly = false → At Resource.start ptr b.resources r →
      ptr ≤ r.stop → r.stop < here → Reference p b consumer here ⟨s,.resource ptr⟩ r.plain
  | chunk {ptr s c} : ptr < here → At Content.offset ptr b.chunks c →
      Accessible p consumer s c.header.kind → Reference p b consumer here ⟨s,.chunk ptr⟩ c.plain
  | hash {name s xs} : p.external name = some xs → Matches p.key (some name) xs →
      Reference p b consumer here ⟨s,.hash name⟩ xs

def readRef (p : Policy) (b : Bank) (consumer : Kind) (here : Nat) (ref : Ref) : Option Bytes := do
  match ref.source with
  | .resource ptr =>
    let r ← b.resources.find? (fun a => a.start == ptr)
    if consumer.repeatOnly = false ∧ ptr ≤ r.stop ∧ r.stop < here then some r.plain else none
  | .chunk ptr =>
    let c ← b.chunks.find? (fun a => a.offset == ptr)
    if ptr < here ∧ Accessible p consumer ref.serialized c.header.kind then some c.plain else none
  | .hash name => fetch p.key p.external name

variable {p : Policy} {b : Bank} {kind : Kind} {here : Nat} {ref : Ref} {xs : Bytes}

theorem readRef_iff : readRef p b kind here ref = some xs ↔ Reference p b kind here ref xs := by
  constructor
  · intro h
    rcases ref with ⟨s,mode⟩
    cases mode with
    | resource ptr =>
      obtain ⟨r,lookup,test⟩ := Option.bind_eq_some_iff.mp h
      split at test
      next cond =>
        cases test
        exact .resource cond.1 (at_iff.mp lookup) cond.2.1 cond.2.2
      next => contradiction
    | chunk ptr =>
      obtain ⟨c,lookup,test⟩ := Option.bind_eq_some_iff.mp h
      split at test
      next cond =>
        cases test
        exact .chunk cond.1 (at_iff.mp lookup) cond.2
      next => contradiction
    | hash name =>
      obtain ⟨external,valid⟩ := fetch_iff.mp h
      exact .hash external valid
  · intro spec
    cases spec with
    | resource plain pos start done =>
      simp [readRef,at_iff.mpr pos,plain,start,done]
    | chunk prev pos legal =>
      simp only [readRef,Option.bind_eq_bind,at_iff.mpr pos,Option.bind_some,prev,legal,
        and_self,↓reduceIte]
    | hash e valid => exact fetch_iff.mpr ⟨e,valid⟩

def Source.pointer : Source → Option Nat
  | .resource ptr | .chunk ptr => some ptr
  | .hash _ => none

theorem Reference.backwards {v : Nat} (ok : Reference p b kind here ref xs)
    (localRef : ref.source.pointer = some v) : v < here := by
  cases ok <;> simp [Source.pointer] at localRef <;> omega

/-- Even when aliases refer to different fragments, an internal hop
    from a consumer to any part of its dependency decreases position. -/
inductive Dependency : Nat → Nat → Prop where
  | part {ptr here s p b k xs} {r : Resource} : Reference p b k here ⟨s,.resource ptr⟩ xs →
      At Resource.start ptr b.resources r → ∀ offset, ptr ≤ offset → offset ≤ r.stop →
      Dependency here offset
  | single {ptr here s p b k xs} : Reference p b k here ⟨s,.chunk ptr⟩ xs → Dependency here ptr

inductive Path : Nat → Nat → Prop where
  | one {a b} : Dependency a b → Path a b
  | step {a b c} : Dependency a b → Path b c → Path a c

theorem Dependency.descends {a b : Nat} (d : Dependency a b) : b < a := by
  cases d with
  | part h loc _ _ _ =>
    cases h with
    | resource _ other _ _ =>
      have := loc.unique other
      subst_vars
      omega
  | single h => exact h.backwards rfl

theorem Path.shorter {a b : Nat} (path : Path a b) : b < a := by
  induction path with
  | one h => exact h.descends
  | step h _ ih => exact Nat.lt_trans ih h.descends

theorem acyclic (a : Nat) : ¬Path a a := fun path => Nat.lt_irrefl _ path.shorter

end RCompress.Container
