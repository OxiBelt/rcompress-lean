import RCompress.Formats.Brotli.Snapshots.Order.TransferThreshold

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- No list-length scan or row split on the rejected branch. -/
@[noinline] def inspect (v : Policy) (n : Nat) (xs : List Nat) (len : Nat)
    (b : Row) (u inc : Nat) :=
  if live u len then
    if inc ≤ charge b n len u then Event.rejected
    else Event.tried (assess v n u (family u xs))
  else Event.outside

def advanceWith (v : Policy) (n : Nat) (xs : List Nat) (len j : Nat) (a : Cursor) : Cursor :=
  let grows := j+1 == 2*a.table.width
  let b := update a.table j
  let e := inspect v n xs len b (j+1) a.state.best.bytes
  let state := State.mk (e.keep a.state.best) (a.state.cost.add a.state.best e)
  ⟨b,state,a.doubles + if grows then 1 else 0⟩

@[noinline] def finish (v : Policy) (n : Nat) (xs : List Nat) (len : Nat) :=
  (budget len).fold (fun j _ => advanceWith v n xs len j) (start n xs)

theorem inspectEq (v : Policy) (n : Nat) (xs : List Nat) (b : Row) (u inc : Nat) :
    inspect v n xs xs.length b u inc = filter v n xs b u inc := rfl

theorem stepEq (v : Policy) (n : Nat) (xs : List Nat) :
    advanceWith v n xs xs.length = step v n xs := rfl

theorem finishEq (v : Policy) (n : Nat) (xs : List Nat) {len : Nat} (size : len = xs.length) :
    finish v n xs len = complete v n xs := by subst len;rfl

theorem finished (v : Policy) {n : Nat} {xs : List Nat} (ok : Scope n xs) :
    (finish v n xs xs.length).state = Prune.sweep independent v n xs (periods xs.length) :=
  done v ok

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
