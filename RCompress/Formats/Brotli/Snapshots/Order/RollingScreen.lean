import RCompress.Formats.Brotli.Snapshots.Order.AscendingUnits

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Palette

def budget (len : Nat) := (len-1)/8

@[noinline] def complete (v : Policy) (n : Nat) (xs : List Nat) :=
  run v n xs (budget xs.length)

def select (v : Policy) (base vs : List UInt64) :=
  complete v base.length (ranks base vs)

def output (v : Policy) (base vs : List UInt64) :=
  emit base vs (select v base vs).state.best

variable (v : Policy) {base vs : List UInt64}

theorem done {n : Nat} {xs : List Nat} (ok : Scope n xs) :
    (complete v n xs).state = Prune.sweep independent v n xs (periods xs.length) :=
  (prefixEq v ok (budget xs.length)).2

theorem same (ok : Eligible base vs) :
    (select v base vs).state = propose independent v (periods vs.length) base vs := by
  rw [select,done v (Prune.scope ok),propose]
  simp [ranks]

theorem agrees (ok : Eligible base vs) :
    output v base vs = make independent v (periods vs.length) base vs := by
  rw [output,same v ok,make]

theorem available (ok : Eligible base vs) (i : Nat) :
    (output v base vs).lookup i = vs[i]? := by
  rw [agrees v ok,retrieve independent v _ ok]

theorem global (ok : Eligible base vs) (u : Nat) {other : List UInt64}
    (legal : Represents other vs) :
    (output v base vs).bytes ≤ (Page.Ends.table u other vs).bytes := by
  rw [agrees v ok]
  exact allPeriods independent v ok u legal

theorem resources (ok : Eligible base vs) :
    let r := select v base vs
    2*r.table.masks.size ≤ 8192 ∧ r.doubles = (budget vs.length).log2 := by
  have s := Prune.scope ok
  have h := residentSize v s (budget (ranks base vs).length)
  have l := stages v s (budget (ranks base vs).length)
  have g := (size (ranks base vs)).mpr s.rows
  simp only [select,complete,h,l]
  rw [show (ranks base vs).length = vs.length by simp [ranks]]
  exact ⟨by omega,rfl⟩

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
