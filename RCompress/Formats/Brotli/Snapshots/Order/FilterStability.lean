import RCompress.Formats.Brotli.Snapshots.Order.SweepBound

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

variable {n u : Nat} {xs : List Nat}

theorem uncached (v w : Policy) (s : Scope n xs) (pos : 0 < u) :
    assess v n u (family u xs) = assess w n u (family u xs) := by
  have room := ready pos (xs := xs) s.rows
  unfold assess
  rw [Family.invariant v.rates v.hint v.cap room s.labels,
    Family.invariant w.rates w.hint w.cap room s.labels]

theorem projected (h : Filter) (v : Policy) (s : Scope n xs) (u : Nat) (a : State) :
    (advance h v n xs a u).best =
      if live u xs.length then prefer a.best (assess v n u (family u xs)).row else a.best := by
  simp only [advance,check]
  split
  next active =>
    split
    next reject =>
      have ok := prices v s active.1
      have bound := h.sound (Tail.valid active.1 s.valid) (short u xs) ok.accurate.1
      have le : a.best.bytes ≤ (assess v n u (family u xs)).row.bytes :=
        Nat.le_trans reject bound
      exact (stable le).symm
    next => rfl
  next => rfl

theorem nextSame (h k : Filter) (v w : Policy) (s : Scope n xs) (u : Nat)
    {a b : State} (same : a.best = b.best) :
    (advance h v n xs a u).best = (advance k w n xs b u).best := by
  rw [projected h v s,projected k w s,same]
  split
  next on => rw [uncached v w s on.1]
  next => rfl

theorem sameOrder (h k : Filter) (v w : Policy) (s : Scope n xs) (us : List Nat)
    {a b : State} (same : a.best = b.best) :
    (scan h v n xs a us).best = (scan k w n xs b us).best := by
  induction us generalizing a b with
  | nil => exact same
  | cons u us ih => exact ih (nextSame h k v w s u same)

theorem sameProposal (h k : Filter) (v w : Policy) (s : Scope n xs) (us : List Nat) :
    (sweep h v n xs us).best = (sweep k w n xs us).best := sameOrder h k v w s us rfl

theorem sameBytes (h k : Filter) (v w : Policy) (us : List Nat) {base vs : List UInt64}
    (ok : Eligible base vs) : make h v us base vs = make k w us base vs := by
  rw [make,make,propose,propose,sameProposal h k v w (scope ok)]

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
