import RCompress.Formats.Brotli.Snapshots.Order.PeriodGate

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

structure Meter where
  outside : Nat := 0
  rejected : Nat := 0
  solved : Nat := 0
  calls : Nat := 0
  improvements : Nat := 0
  deriving Repr, BEq

def Meter.add (m : Meter) (a : Proposal) : Event → Meter
  | .outside => { m with outside := m.outside+1 }
  | .rejected => { m with rejected := m.rejected+1 }
  | .tried b => { m with
      solved := m.solved+1
      calls := m.calls+b.calls
      improvements := m.improvements+if b.row.bytes < a.bytes then 1 else 0 }

structure State where
  best : Proposal
  cost : Meter := {}
  deriving Repr, BEq

variable (h : Filter) (v : Policy) (n : Nat) (xs : List Nat)

def advance (a : State) (u : Nat) : State :=
  let e := check h v n xs u a.best.bytes
  ⟨e.keep a.best,a.cost.add a.best e⟩

def scan (a : State) (us : List Nat) := us.foldl (advance h v n xs) a
def sweep (us : List Nat) := scan h v n xs { best := plain n xs } us

variable {n xs} {a : State} {us : List Nat}

theorem falls (a : State) (us : List Nat) :
    (scan h v n xs a us).best.bytes ≤ a.best.bytes := by
  induction us generalizing a with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    rw [scan,List.foldl_cons]
    exact Nat.le_trans (ih (advance h v n xs a u)) (reduces _ _)

theorem outcome (s : Scope n xs) (init : a.best.Accurate n xs) (us : List Nat) :
    let b := (scan h v n xs a us).best
    b.Accurate n xs ∧ b.unit ∈ a.best.unit::us := by
  induction us generalizing a with
  | nil => exact ⟨init,List.mem_cons_self⟩
  | cons u us ih =>
    have p := progress h v s u init
    let b := advance h v n xs a u
    obtain ⟨ok,mem⟩ := ih (a := b) p.1
    refine ⟨ok,?_⟩
    rcases List.mem_cons.mp mem with eq|later
    · rcases p.2 with keep|fresh
      · exact List.mem_cons.mpr (.inl (eq.trans keep))
      · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl (eq.trans fresh)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later)

theorem dominatesAll (s : Scope n xs) (a : State) {u : Nat} (hit : u ∈ us)
    (act : live u xs.length) {o : List Nat} (perm : o.Perm (List.range n)) :
    (scan h v n xs a us).best.bytes ≤ Page.Ends.quote u (rank o xs) := by
  induction us generalizing a with
  | nil => contradiction
  | cons j us ih =>
    rcases List.mem_cons.mp hit with rfl|later
    · exact Nat.le_trans (falls h v (advance h v n xs a u) us) (competes h v s act _ perm)
    · exact ih (advance h v n xs a j) later

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
