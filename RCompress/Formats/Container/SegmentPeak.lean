import RCompress.Formats.Container.ArchiveProfile

namespace RCompress.Wire.Occupancy

variable {σ τ α β : Type}

/-- An embedded reader keeps its own cursor until the last byte.
    The host can replace the final transition with any commitment,
    including refusal or immediate handoff to another consumer. -/
structure Segment (host : Consumer σ α) (inner : Consumer τ β)
    (outerCost : σ → Nat) (innerCost : τ → Nat) (put : Nat → τ → σ) : Prop where
  charge : ∀ n u, outerCost (put n u) = innerCost u
  jump : ∀ n u b, host.step (put (n+1) u) b = (inner.step u b).map (put n)

namespace Segment

variable {host : Consumer σ α} {inner : Consumer τ β}
    {outerCost : σ → Nat} {innerCost : τ → Nat} {put : Nat → τ → σ}
    (h : Segment host inner outerCost innerCost put)

include h

theorem proper (n : Nat) (u : τ) (xs : Bytes) (ok : xs.length ≤ n) :
    host.offer (put n u) xs = (inner.offer u xs).map (put (n-xs.length)) := by
  induction xs generalizing n u with
  | nil => rfl
  | cons b bs ih =>
    cases n with
    | zero => simp at ok
    | succ n =>
      rw [head,head,h.jump,List.length_cons,Nat.succ_sub_succ_eq_sub]
      cases inner.step u b with
      | none => rfl
      | some t => exact ih n t (Nat.le_of_succ_le_succ ok)

theorem same (n : Nat) (u : τ) (xs : Bytes) (ok : xs.length ≤ n+1) :
    before host outerCost (put n u) xs = before inner innerCost u xs := by
  induction xs generalizing n u with
  | nil => rfl
  | cons b bs ih =>
    cases n with
    | zero =>
      have len : bs.length = 0 := by rw [List.length_cons] at ok;omega
      obtain rfl := List.eq_nil_of_length_eq_zero len
      rw [last,last,h.charge]
    | succ n =>
      rw [before,before,h.jump,h.charge]
      cases inner.step u b with
      | none => rfl
      | some t => exact congrArg (max (innerCost u)) (ih n t (Nat.le_of_succ_le_succ ok))

theorem exact {n : Nat} {u : τ} {xs : Bytes} {v : σ} (size : xs.length = n+1)
    (done : host.offer (put n u) xs = some v) :
    peak host outerCost (put n u) xs = max (before inner innerCost u xs) (outerCost v) := by
  rw [endpoint host outerCost done,h.same n u xs (Nat.le_of_eq size)]

end Segment
end RCompress.Wire.Occupancy

namespace RCompress.Container.Stream.Pressure
open Wire Route
open Wire.Varint.Stream.Terminal (Cell)

def carry (i : Nat) (z : Control) (m : Extraction.State) (code : Cell)
    (more : Nat) (q : Body) := Packed.State.body i z m code ⟨more,q⟩

theorem enclosed (p : Policy) (s : Brotli.Standard) (k cap i : Nat)
    (z : Control) (m : Extraction.State) (code : Cell) :
    Occupancy.Segment (Packed.consumer p s k cap) reader packed active (carry i z m code) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro n q b
  change Packed.output p s k i z m code (Segment.next reader ⟨n+1,q⟩ b) = _
  rw [Segment.next]
  dsimp only
  cases reader.step q b <;> rfl

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure
open Wire Route Occupancy

theorem buffered (q : Debt) (rev bs : Bytes) (b : UInt8) :
    before reader active (.other q rev) (b::bs) = q.volume + (rev.length+bs.length) := by
  induction bs generalizing rev b with
  | nil => rw [last];rfl
  | cons x xs ih =>
    have eq : reader.step (.other q rev) b = some (.other q (b::rev)) := rfl
    rw [before,eq]
    simp only [ih,active,List.length_cons]
    omega

theorem padding (q : Debt) (n : Nat) (b : UInt8) (xs : Bytes) :
    before reader active (.zeros q n) (b::xs) = q.volume := by
  induction xs generalizing b n with
  | nil => rw [last];rfl
  | cons x xs ih =>
    have eq : reader.step (.zeros q n) b =
        if b = 0 then some (.zeros q (n+1)) else none := rfl
    rw [before,eq]
    by_cases e : b = 0 <;> simp [e,ih,active]

theorem index (z : Match.Progress) (xs : Bytes) :
    before reader active (.special z) xs =
    before Match.stream (fun y => (Match.Residency.held y).total) z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [before,before,show reader.step (.special z) x =
      (Match.stream.step z x).map Body.special from rfl]
    cases Match.stream.step z x with
    | none => rfl
    | some t => exact congrArg (max (active (.special z))) (ih t)

theorem zero (i : Nat) (q : Debt) (xs : Bytes) :
    before reader active (.initial i q) (0::xs) = q.volume := by
  cases xs with
  | nil => rw [last];rfl
  | cons b bs =>
    rw [before,show reader.step (.initial i q) 0 = some (.zeros q 1) from rfl]
    simp only [padding,active,Nat.max_self]

theorem regular (i : Nat) (q : Debt) (b : UInt8) (xs : Bytes) (nz : b ≠ 0) (ordinary : b ≠ 9) :
    before reader active (.initial i q) (b::xs) = q.volume + xs.length := by
  cases xs with
  | nil => rw [last];rfl
  | cons x bs =>
    have first : reader.step (.initial i q) b = some (.other q [b]) :=
      by simp [reader,beginAt,nz,ordinary]
    rw [before,first]
    simp only [buffered,active,List.length_nil,List.length_cons]
    omega

end RCompress.Container.Stream.Pressure

namespace RCompress.Container.Stream.Pressure
open Wire Occupancy Route Match.Residency

theorem headers {prior : List Entry} {i : Nat} {xs : Bytes} {out : Debt}
    (ok : Match.stream.finish (Match.openDir i (Match.start prior)) xs = some out) :
    max (before Match.stream (fun y => (held y).total)
      (Match.openDir i (Match.start prior)) xs) out.volume = max (Debt.bytes prior) out.volume := by
  let z := Match.openDir i (Match.start prior)
  let w := fun y => (held y).total
  have eq (m : Nat) : Occupancy.peak Match.stream w z xs ≤ m ↔
      max (Debt.bytes prior) out.volume ≤ m :=
    (Occupancy.exact ..).symm.trans (budget ok m)
  have same := Nat.le_antisymm ((eq _).mpr (Nat.le_refl _)) ((eq _).mp (Nat.le_refl _))
  obtain ⟨u,trace,done⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only [z,w] at same
  rw [endpoint _ _ trace,complete done,Held.total,Nat.zero_add] at same
  exact same

theorem directory {rev : List Entry} {i : Nat} {xs : Bytes} {out : Debt}
    (ok : Match.stream.finish (Match.openDir i (Match.start rev.reverse)) xs = some out) :
    max (before reader active (.initial i (.prior rev)) (9::xs)) out.volume =
      max (Debt.prior rev).volume out.volume := by
  have h := headers ok
  have eq : Debt.bytes rev.reverse = (Debt.prior rev).volume := by
    simp [Debt.bytes,Debt.volume,Debt.live]
  rw [eq] at h
  have tag : reader.step (.initial i (.prior rev)) 9 =
      some (.special (Match.openDir i (Match.start rev.reverse))) := rfl
  rw [before,tag]
  simp only [active,index,Nat.max_assoc,h]
  omega

end RCompress.Container.Stream.Pressure
