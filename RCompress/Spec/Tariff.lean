import RCompress.Algorithms.RecentPolicy
import RCompress.Algorithms.SlotTable

namespace RCompress.Brotli.Encode.Optimal
open Cache

/-- An unavailable symbol has price none. A live zero-bit word has
    price some 0. Extras are charged separately by the packet. -/
structure Rates where
  commands : Nat → Option Nat
  distances : Nat → Option Nat

def Rates.ref (p : Rates) (q : Packet) : Option Nat :=
  match q.distance with
  | none => some 0
  | some i => p.distances i.code

def fare (mode : Config) (p : Rates) (q : Packet) : Option Nat := do
  return (← p.commands q.tag) + (← p.ref q) + extras mode.params q

inductive Costed (mode : Config) (p : Rates) : List Packet → Nat → Prop where
  | nil : Costed mode p [] 0
  | cons {q qs fee cost} : fare mode p q = some fee → Costed mode p qs cost →
      Costed mode p (q::qs) (fee+cost)

structure Answer where
  amount : Nat
  packets : List Packet
  deriving Inhabited, Repr, DecidableEq, BEq

def Answer.sound (mode : Config) (p : Rates) (r : Recent) (ps : List Phrase) (a : Answer) :=
  (∃ t, Schedule mode.params r ps a.packets t) ∧ Costed mode p a.packets a.amount

structure Best (mode : Config) (p : Rates) (r : Recent) (ps : List Phrase)
    (answer : Option Answer) : Prop where
  sound : ∀ a, answer = some a → a.sound mode p r ps
  cover : ∀ a : Answer, a.sound mode p r ps → ∃ b, answer = some b ∧ b.amount ≤ a.amount

def start : Answer := ⟨0,[]⟩

variable {p : Rates} {r t : Recent} {mode : Config} {q alt : Packet} {part : Phrase}
  {v : Live} {i : Slot}

theorem transfer (p : Rates) (eq : Equivalent mode.params alt q) : fare mode p alt = fare mode p q := by
  simp only [fare,Rates.ref,eq.tag,eq.distance,eq.extra]

theorem empty (mode : Config) (p : Rates) (r : Recent) : Best mode p r [] (some start) := by
  constructor
  · intro a eq;cases eq;exact ⟨⟨r,.nil _⟩,.nil⟩
  · intro a _;exact ⟨_,rfl,Nat.zero_le _⟩

def destination (b : Recent) (i : Slot) (part : Phrase) (q : Packet) :=
  match part,q.index with
  | .back _ d _,some index => shift b d index.code i
  | _,_ => i

theorem next_slot (live : v.allowed.enabled i)
    (ok : Spells mode.params (view v.base i) part q t) :
    let j := destination v.base i part q
    (fast v part).allowed.enabled j ∧ t = view (fast v part).base j := by
  rw [fast_eq]
  cases ok with
  | tail => exact ⟨live,rfl⟩
  | @back xs d n hide index good valid skip =>
    refine ⟨?_,record valid⟩
    change (v.allowed.tick (decide (d = v.base.last))).enabled (shift v.base d index.code i) = true
    rw [transition,shift]
    split
    next zero =>
      have short := (Index.short valid (by omega)).2.2
      rw [zero] at short
      exact .inl ⟨decide_eq_true (short.symm.trans (first v.base i)),live⟩
    next => exact .inr ⟨i,live,code ..⟩

end RCompress.Brotli.Encode.Optimal
