import RCompress.Formats.Brotli.Snapshots.Order.CachedWidths

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta

/-- The original input is sliced only on the paid branch. -/
@[noinline] def filter (v : Policy) (n : Nat) (xs : List Nat)
    (b : Row) (u inc : Nat) : Event :=
  if live u xs.length then
    if inc ≤ charge b n xs.length u then .rejected
    else .tried (assess v n u (family u xs))
  else .outside

def visit (v : Policy) (n : Nat) (xs : List Nat)
    (b : Row) (u : Nat) (a : State) : State :=
  let e := filter v n xs b u a.best.bytes
  ⟨e.keep a.best,a.cost.add a.best e⟩

variable {n u : Nat} {xs : List Nat} {b : Row}

theorem verdict (v : Policy) (ok : Scope n xs) (ready : Band.Ready word xs u b) (inc : Nat) :
    filter v n xs b u inc = check independent v n xs u inc := by
  simp only [filter,exactPrice ok ready,check,independent]
  rfl

theorem event (v : Policy) (ok : Scope n xs) (ready : Band.Ready word xs u b) (a : State) :
    visit v n xs b u a = advance independent v n xs a u := by
  simp only [visit,verdict v ok ready,advance]

theorem neverWorse (v : Policy) (ok : Scope n xs) (ready : Band.Ready word xs u b)
    (a : State) : (visit v n xs b u a).best.bytes ≤ a.best.bytes := by
  rw [event v ok ready]
  exact reduces ..

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
