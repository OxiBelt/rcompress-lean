import RCompress.Formats.Brotli.Snapshots.Order.WordMasks

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta

def sumFirst (k : Nat) (f : Nat → Nat) := k.fold (fun i _ s => s+f i) 0

theorem simple (k : Nat) (f : Nat → Nat) : sumFirst k f = ((List.range k).map f).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumFirst at *
    rw [Nat.fold_succ,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,←ih]

def hint (b : Row) (n u k : Nat) : Point :=
  let widthAt := fun i => bits (cardinal n (get b u i))
  ⟨sumFirst k widthAt,widthAt k⟩

def charge (b : Row) (n len u : Nat) :=
  let k := Page.amount (8*u) len-1
  (hint b n u k).bytes u (min (8*u) (len-8*u*k)) (k+1)

variable {xs : List Nat} {n u : Nat} {b : Row}

theorem exactPoint (ok : Scope n xs) (ready : Band.Ready word xs u b) :
    hint b n u (Page.amount (8*u) xs.length-1) = Prune.floor n (family u xs) := by
  simp only [hint,simple,Prune.floor,Prune.demand,family,List.map_map,Function.comp_def,read ok ready]

theorem exactPrice (ok : Scope n xs) (ready : Band.Ready word xs u b) :
    charge b n xs.length u = estimate n u (family u xs) := by
  rw [charge,estimate,exactPoint ok ready]
  simp only [Family.pages,family,List.length_map,List.length_range,Page.length]

theorem safe (ok : Scope n xs) (ready : Band.Ready word xs u b) {inc : Nat}
    (reject : inc ≤ charge b n xs.length u) {order : List Nat}
    (perm : order.Perm (List.range n)) : inc ≤ emitted u xs order := by
  have pos := Nat.lt_of_lt_of_le (monotoneWidth ready.1).1 ready.1.1
  rw [exactPrice ok ready] at reject
  exact Prune.safe pos ok.valid reject perm

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
