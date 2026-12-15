import RCompress.Algorithms.Waves.RollingLimits
import RCompress.Core.Ring

namespace RCompress.LZ.Wave.Local

/-- A preceding-position query is relative to the next insertion point.
    Capacity zero is a permitted fully inert store. -/
structure Recent (α : Type) where
  slots : Array α
  cursor : Nat
  deriving Repr

namespace Recent

variable {α : Type}

def init (n : Nat) (seed : α) : Recent α := ⟨Array.replicate n seed,0⟩

def push (q : Recent α) (v : α) : Recent α :=
  ⟨q.slots.setIfInBounds q.cursor v,Ring.next q.slots.size q.cursor⟩

def read (q : Recent α) (fallback : α) (age : Nat) :=
  q.slots[Ring.loc q.slots.size q.cursor age]?.getD fallback

structure Holds (q : Recent α) (limit t : Nat) (meaning : Nat → α) : Prop where
  size : q.slots.size = limit
  next : q.cursor < max 1 limit
  fetch : ∀ d, 0 < d → d ≤ limit → d ≤ t → ∀ fallback,
    q.read fallback d = meaning (t+1-d)

variable {limit t : Nat} {F G : Nat → α} {q : Recent α}

theorem empty (cap : Nat) (seed : α) (F : Nat → α) :
    (init cap seed).Holds cap 0 F := by
  refine ⟨Array.size_replicate,?_,?_⟩
  · change 0 < max 1 cap;omega
  · intro d a _ b;omega

theorem append (h : q.Holds limit t F) :
    (q.push (F (t+1))).Holds limit (t+1) F := by
  have cur := h.next
  refine ⟨by rw [push,Array.size_setIfInBounds,h.size],?_,?_⟩
  · simp only [push,h.size,Ring.next];split <;> omega
  intro d pos le old fallback
  have head : q.cursor < limit := by omega
  rw [read,push,Array.size_setIfInBounds]
  simp only [h.size]
  cases d with
  | zero => contradiction
  | succ d =>
    by_cases new : d = 0
    · subst d
      rw [Ring.newest head,Array.getElem?_setIfInBounds_self,
        ite_eq_left (by rw [h.size];exact head)]
      rfl
    · obtain ⟨eq,other⟩ := Ring.older head (show 0 < d by omega) (by omega : d < limit)
      rw [eq,Array.getElem?_setIfInBounds_ne other,Nat.succ_sub_succ_eq_sub]
      have hit := h.fetch d (by omega) (by omega) (by omega) fallback
      rwa [read,h.size] at hit

theorem convert (h : q.Holds limit t F)
    (eq : ∀ i, i ≤ t → F i = G i) : q.Holds limit t G :=
  ⟨h.size,h.next,fun d pos le before fallback => (h.fetch d pos le before fallback).trans
    (eq _ (by omega))⟩

theorem wrapped (h : q.Holds limit t F) (nonzero : 0 < limit) (full : limit ≤ t) :
    ∀ fallback, q.slots[q.cursor]?.getD fallback = F (t+1-limit) := by
  intro u
  have old := h.fetch limit nonzero (Nat.le_refl _) full u
  rw [read,h.size] at old
  have prev : Ring.loc limit q.cursor limit = q.cursor := by
    have := h.next
    unfold Ring.loc;split <;> omega
  rwa [prev] at old

end Recent
end RCompress.LZ.Wave.Local
