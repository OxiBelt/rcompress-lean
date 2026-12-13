import RCompress.Spec.NumericUnique
import RCompress.Spec.Phrase
import RCompress.Cost.LiteralWidth

namespace RCompress.Brotli.Encode
open Wire LZ

/-- The encoder distinguishes the ignored tail copy from an implicit
    distance on a real copy. Both can omit the distance field. -/
structure Packet where
  literals : Bytes
  copyLength : Nat
  implicitDistance : Bool
  index : Option Index
  deriving Repr, BEq, DecidableEq, Inhabited

def Packet.command (pkt : Packet) : Command :=
  ⟨pkt.literals.length,pkt.copyLength,pkt.implicitDistance⟩

def Packet.distance (pkt : Packet) :=
  if pkt.implicitDistance then none else pkt.index

def Packet.tag (pkt : Packet) := tagOf pkt.command

inductive Spells (p : Distances) (r : Recent) : Phrase → Packet → Recent → Prop where
  | tail {xs n hide} : Command.Valid ⟨xs.length,n,hide⟩ →
    Spells p r (.tail xs) ⟨xs,n,hide,none⟩ r
  | back {xs d n hide i} : Command.Valid ⟨xs.length,n,hide⟩ → i.Valid p r d →
    (hide = true → i.code = 0) →
    Spells p r (.back xs d n) ⟨xs,n,hide,some i⟩ (r.record i.code d)

inductive Schedule (p : Distances) : Recent → List Phrase → List Packet → Recent → Prop where
  | nil (r : Recent) : Schedule p r [] [] r
  | cons {r t u phrase packet ps qs} : Spells p r phrase packet t → Schedule p t ps qs u →
    Schedule p r (phrase::ps) (packet::qs) u

def litEvents (qs : List Packet) := qs.flatMap (fun q => Write.symbols q.literals)
def cmdEvents (qs : List Packet) := qs.map Packet.tag
def distEvents (qs : List Packet) := qs.filterMap (fun q => q.distance.map Index.code)

variable {p : Distances} {r t u : Recent} {part : Phrase} {packet : Packet}
  {ps : List Phrase} {qs : List Packet}

theorem Spells.valid (spells : Spells p r part packet t) : packet.command.Valid := by
  cases spells <;> assumption

theorem Spells.allowed (spells : Spells p r part packet t) :
    ∀ i, packet.distance = some i → p.allowed i.code := by
  intro i found
  cases spells with
  | tail => simp [Packet.distance] at found
  | @back xs d n hide k _ ok =>
    cases hide with
    | true => contradiction
    | false => cases found;exact ok.1

theorem Schedule.events (sched : Schedule p r ps qs t) :
    litEvents qs = ps.flatMap (fun q => Write.symbols q.literals) ∧
    (∀ i ∈ litEvents qs, i < 256) ∧ (∀ i ∈ cmdEvents qs, i < 704) ∧
    (∀ i ∈ distEvents qs, p.allowed i) := by
  induction sched with
  | nil => exact ⟨rfl,by simp [litEvents],by simp [cmdEvents],by simp [distEvents]⟩
  | @cons r t u phrase packet ps qs spell tail ih =>
    have same : packet.literals = phrase.literals := by cases spell <;> rfl
    obtain ⟨lits,words,cmds,dists⟩ := ih
    refine ⟨?_,List.forall_mem_append.mpr ⟨Write.Flat.byte_bound _,words⟩,
      List.forall_mem_cons.mpr ⟨(command_roundtrip spell.valid []).1,cmds⟩,?_⟩
    · rw [List.flatMap_cons,← lits,← same];rfl
    · intro i hit
      rw [distEvents,List.filterMap_cons] at hit
      cases eq : packet.distance with
      | none => rw [eq] at hit;exact dists _ hit
      | some code =>
        rw [eq] at hit
        rcases List.mem_cons.mp hit with rfl|mem
        · exact spell.allowed _ eq
        · exact dists _ mem

theorem Schedule.count (sched : Schedule p r ps qs t) :
    qs.length = ps.length ∧ (distEvents qs).length ≤ qs.length := by
  refine ⟨?_,List.length_filterMap_le ..⟩
  induction sched with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

end RCompress.Brotli.Encode
