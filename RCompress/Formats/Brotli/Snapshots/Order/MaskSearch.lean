import RCompress.Formats.Brotli.Snapshots.Order.MaskDecisions

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

def step (g : Gather) (v : Policy) (n len j : Nat) (a : Cursor) : Cursor :=
  let grows := j+1 == 2*a.table.width
  let b := update a.table j
  let e := Scored.check g v n len (j+1) b a.state.best.bytes
  let state := State.mk (e.keep a.state.best) (a.state.cost.add a.state.best e)
  ⟨b,state,a.doubles + if grows then 1 else 0⟩

/-- After initialization, no original ordinal list enters this fold. -/
@[noinline] def run (g : Gather) (v : Policy) (n len : Nat) (start : Cursor) (k : Nat) : Cursor :=
  k.fold (fun j _ => step g v n len j) start

@[noinline] def search (g : Gather) (v : Policy) (n : Nat) (xs : List Nat) : State :=
  let len := xs.length
  (run g v n len (Ranges.start n xs) (Ranges.budget len)).state

variable (g : Gather) (v : Policy) {n : Nat} {xs : List Nat}

theorem stepEq (ok : Scope n xs) {a : Cursor} {j : Nat} (ready : Ready xs j a) :
    Scored.step g v n xs.length j a = Ranges.step v n xs j a := by
  have now := prepared ok ready
  simp only [Scored.step,Ranges.step,visit,Scored.agrees g v ok now,verdict v ok now]

theorem prefixEq (ok : Scope n xs) (k : Nat) :
    run g v n xs.length (Ranges.start n xs) k = Ranges.run v n xs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have cont (s : Cursor) :
        run g v n xs.length s (k+1) = step g v n xs.length k (run g v n xs.length s k) :=
      Nat.fold_succ ..
    rw [cont,ih,again,stepEq g v ok (Ranges.prefixEq v ok k).1]

theorem complete (ok : Scope n xs) :
    search g v n xs = Prune.sweep independent v n xs (periods xs.length) := by
  simp only [search,prefixEq g v ok]
  exact done v ok

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
