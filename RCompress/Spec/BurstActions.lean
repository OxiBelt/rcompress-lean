import RCompress.Algorithms.BurstTicket

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

structure Item where
  literals : Bytes
  length : Nat
  deriving Repr, BEq, Inhabited

def Item.part (s : Item) (d : Nat) := Phrase.back s.literals d s.length
def segment (d : Nat) (ss : List Item) := ss.map (·.part d)

def holds (s : Item) : List Packet :=
  (if canSkip s.literals s.length then [repeatPacket s.literals s.length] else []) ++
  [ordinaryPacket s.literals s.length ⟨0,0⟩]

def insertion (p : Rates) (s : Item) : Option Nat := do
  let q := ordinaryPacket s.literals s.length ⟨0,0⟩
  return (← p.commands q.tag) + (tailOf q.command).length

inductive Act where
  | hold (q : Packet)
  | push (s : Item)
  deriving Inhabited, BEq, Repr

def Act.packet (f : Pass) (i : Slot) : Act → Packet
  | .hold q => q
  | .push s => ordinaryPacket s.literals s.length (chosen f i)

def Act.next (i : Slot) : Act → Slot
  | .hold _ => i
  | .push _ => hop i

def Act.change (t : Count) : Act → Count
  | .hold _ => t
  | .push _ => t.succ

def Act.rate (m : Config) (p : Rates) : Act → Option Nat
  | .hold q => fare m p q
  | .push s => insertion p s

def menu (s : Item) := Act.push s :: (holds s).map Act.hold

variable {m : Config} {p : Rates} {r : Recent} {i : Slot} {s : Item}
  {q : Packet} {w k : Nat} {j : Index} {z : Recent}

theorem breakdown (s : Item) (j : Index) :
    fare m p (ordinaryPacket s.literals s.length j) =
      plus (insertion p s) (toll m p j) := by
  cases a : p.commands (ordinaryPacket s.literals s.length j).tag <;>
    cases b : p.distances j.code <;>
    simp [fare,Rates.ref,extras,plus,insertion,toll,Packet.tag,Packet.distance,
      ordinaryPacket,Packet.command] at a b ⊢ <;> simp [a,b,Nat.add_assoc,Nat.add_left_comm]

theorem holdOK (width : legal w) (ok : Feasible w (s.part r.last)) (hit : q ∈ holds s)
    (m : Config) (i : Slot) : Spells m.params (view r i) (s.part r.last) q (view r i) := by
  have same : following (view r i) (s.part r.last) q = view r i := by
    rcases List.mem_append.mp hit with a|a
    · split at a
      · rw [List.mem_singleton.mp a];rfl
      · contradiction
    · rw [List.mem_singleton.mp a];rfl
  suffices mem : q ∈ copyMenu m (view r i) s.literals r.last s.length by
    have good := (copy_exact width ok).mp mem
    unfold Item.part at same
    rw [same] at good;exact good
  rw [copyMenu,Cache.first,beq_self_eq_true,Bool.true_and,List.mem_append]
  rcases List.mem_append.mp hit with a|a
  · exact Or.inl a
  · rw [List.mem_singleton.mp a]
    exact Or.inr (List.mem_map.mpr ⟨⟨0,0⟩,by simp [aliases,aliasCodes,around,Cache.first],rfl⟩)

theorem pushOK (width : legal w) (ok : Feasible w (s.part r.last))
    (hit : bill (memo m p r) i = some k) :
    Spells m.params (view r i) (s.part r.last) ((Act.push s).packet (memo m p r) i) (view r (hop i)) := by
  obtain ⟨found,pos,_⟩ := fromBill hit
  have go := (copy_exact (mode := m) (r := view r i) width ok).mp
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,found,rfl⟩))
  simp only [following,ordinaryPacket,pushed r i pos] at go
  exact go

end RCompress.Brotli.Encode.Optimal.Burst
