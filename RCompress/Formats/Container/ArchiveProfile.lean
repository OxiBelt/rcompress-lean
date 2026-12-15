import RCompress.Formats.Container.PackedArchive
import RCompress.Formats.Container.PacketRetention

namespace RCompress.Wire.Occupancy

variable {σ α : Type} (d : Consumer σ α) (charge : σ → Nat)

/-- Includes the two endpoints and every successful intermediate state,
    even on an input whose last transition is a refusal. -/
def Within (z : σ) (xs : Bytes) (m : Nat) :=
  ∀ u v, xs = u++v → ∀ t, d.offer z u = some t → charge t ≤ m

/-- Charge before each attempt. This excludes the state just after
    the last byte of a nonempty, fully consumed span. -/
def before (z : σ) : Bytes → Nat
  | [] => 0
  | b::bs =>
    match d.step z b with
    | none => charge z
    | some t => max (charge z) (before t bs)

def peak (z : σ) : Bytes → Nat
  | [] => charge z
  | b::bs =>
    match d.step z b with
    | none => charge z
    | some t => max (charge z) (peak t bs)

theorem head (z : σ) (b : UInt8) (xs : Bytes) :
    d.offer z (b::xs) = (d.step z b).bind (fun t => d.offer t xs) := by
  rw [Consumer.offer,List.foldlM_cons];rfl

theorem singleton (z : σ) (b : UInt8) : d.offer z [b] = d.step z b := by
  rw [head];cases d.step z b <;> rfl

theorem empty (z : σ) (m : Nat) : Within d charge z [] m ↔ charge z ≤ m := by
  constructor
  · exact fun h => h [] [] rfl z rfl
  · rintro ok u v e t h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
    cases h;exact ok

theorem cons (z : σ) (b : UInt8) (xs : Bytes) (m : Nat) :
    Within d charge z (b::xs) m ↔ charge z ≤ m ∧
      ∀ t, d.step z b = some t → Within d charge t xs m := by
  constructor
  · intro h
    refine ⟨h [] _ rfl z rfl,?_⟩
    rintro t first u v rfl s hit
    exact h (b::u) v rfl s (by rw [head,first];exact hit)
  · rintro ⟨now,rest⟩ (_|⟨a,u⟩) v eq t ok
    · cases ok;exact now
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      rw [head] at ok
      obtain ⟨s,hit,yes⟩ := Option.bind_eq_some_iff.mp ok
      exact rest s hit u v rfl t yes

theorem exact (z : σ) (xs : Bytes) (m : Nat) :
    Within d charge z xs m ↔ peak d charge z xs ≤ m := by
  induction xs generalizing z with
  | nil => exact empty d charge z m
  | cons b bs ih =>
    rw [cons,peak]
    cases d.step z b <;> simp [Nat.max_le,ih]

theorem endpoint {z t : σ} {xs : Bytes} (ok : d.offer z xs = some t) :
    peak d charge z xs = max (before d charge z xs) (charge t) := by
  induction xs generalizing z with
  | nil => cases ok; simp [peak,before]
  | cons b xs ih =>
    rw [head] at ok
    obtain ⟨r,start,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [peak,before,start];simp only [ih rest,Nat.max_assoc]

theorem append {z t : σ} {xs : Bytes} (ok : d.offer z xs = some t) (ys : Bytes) :
    peak d charge z (xs++ys) = max (peak d charge z xs) (peak d charge t ys) := by
  induction xs generalizing z with
  | nil =>
    cases ok
    have le := ((exact d charge t ys _).mpr (Nat.le_refl _)) [] ys rfl t rfl
    exact (Nat.max_eq_right le).symm
  | cons b xs ih =>
    rw [head] at ok
    obtain ⟨r,start,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.cons_append,peak,peak,start];simp only [ih rest,Nat.max_assoc]

end RCompress.Wire.Occupancy

namespace RCompress.Wire.Occupancy

variable {σ α : Type} (d : Consumer σ α) (charge : σ → Nat)

theorem add {z t : σ} {xs : Bytes} (ok : d.offer z xs = some t) (ys : Bytes) :
    before d charge z (xs++ys) = max (before d charge z xs) (before d charge t ys) := by
  induction xs generalizing z with
  | nil => cases ok;simp [before]
  | cons b xs ih =>
    rw [head] at ok
    obtain ⟨r,start,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.cons_append,before,before,start];simp only [ih rest,Nat.max_assoc]

theorem last (z : σ) (b : UInt8) : before d charge z [b] = charge z := by
  rw [before];cases d.step z b <;> simp [before]

theorem first (z : σ) (b : UInt8) (xs : Bytes) :
    charge z ≤ before d charge z (b::xs) := by
  rw [before];cases d.step z b <;> simp [Nat.le_max_left]

theorem lower (z : σ) (xs : Bytes) : charge z ≤ peak d charge z xs :=
  ((exact d charge z xs _).mpr (Nat.le_refl _)) [] xs rfl z rfl

theorem split {z t : σ} {xs : Bytes} (ok : d.offer z xs = some t) (ys : Bytes) :
    peak d charge z (xs++ys) = max (before d charge z xs) (peak d charge t ys) := by
  rw [append d charge ok,endpoint d charge ok,Nat.max_assoc,Nat.max_eq_right (lower ..)]

end RCompress.Wire.Occupancy

namespace RCompress.Container.Stream.Pressure
open Wire

/-- Variable octets in flight across packet cuts. Fixed registers,
    counters, entries themselves and decoded resources are separate. -/
def active : Route.Body → Nat
  | .initial _ q => q.volume
  | .zeros q _ => q.volume
  | .special z => (Match.Residency.held z).total
  | .other q rev => q.volume + rev.length

def owed (u : Route.Position) := u.2.1.pending.volume

def packed : Packed.State → Nat
  | .boundary u | .length u _ => owed u
  | .body _ _ _ _ t => active t.state
  | .invalid => 0

def packet : Packed.Packet → Nat
  | .header _ => 0
  | .active z => packed z

def raw {cap : Nat} : Extraction.Checkpoint cap → Nat
  | .header _ => 0
  | .words (.boundary u) => owed u
  | .words (.inside u t) => owed u + retained t

theorem ledger {cap : Nat} (n : Nat) (z : Extraction.Checkpoint cap) :
    raw z = ((Extraction.ledger n z).map (fun x => x.headers+x.buffered)).getD 0 := by
  rcases z with _ | (⟨_,_,_⟩|⟨⟨_,_,_⟩,_⟩)
  · rfl
  · exact (Nat.add_zero _).symm
  · rfl

def cost (p : Policy) (s : Brotli.Standard) (k cap : Nat) (xs : Bytes) :=
  Occupancy.peak (Packed.driver false p s k cap) packet (.header Frame.signature) xs

def old (p : Policy) (s : Brotli.Standard) (k cap : Nat) (xs : Bytes) :=
  Occupancy.peak ((Extraction.driver p s k).consumer cap) raw (.header Frame.signature) xs

end RCompress.Container.Stream.Pressure
