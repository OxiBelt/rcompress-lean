import RCompress.Formats.Brotli.Snapshots.Order.RowLength

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

def useTable (cap len : Nat) := decide (18 ≤ len ∧ 2*Page.amount 8 len ≤ cap)

def selected (cap len : Nat) :=
  if useTable cap len then rollingCost len else plainCost len

theorem policy (cap len : Nat) :
    useTable cap len ↔ (rollingCost len).traffic < (plainCost len).traffic ∧
      (rollingCost len).storage ≤ cap := by
  rw [crossover]
  simp [useTable,rollingCost]

theorem minimum (cap len : Nat) :
    let m := selected cap len
    m.storage ≤ cap ∧ m.traffic ≤ (plainCost len).traffic ∧
    ((rollingCost len).storage ≤ cap → m.traffic ≤ (rollingCost len).traffic) := by
  simp only [selected]
  split
  next yes =>
    have h := (policy ..).mp yes
    exact ⟨h.2,Nat.le_of_lt h.1,fun _ => Nat.le_refl _⟩
  next no =>
    refine ⟨Nat.zero_le cap,Nat.le_refl _,fun low => ?_⟩
    exact Nat.le_of_not_gt fun cheaper => no ((policy ..).mpr ⟨cheaper,low⟩)

def adaptive (v : Policy) (cap n : Nat) (xs : List Nat) : State :=
  let len := xs.length
  if useTable cap len then (finish v n xs len).state
  else Prune.sweep independent v n xs (periods len)

theorem preserves (v : Policy) (cap : Nat) {n : Nat} {xs : List Nat} (ok : Scope n xs) :
    adaptive v cap n xs = Prune.sweep independent v n xs (periods xs.length) := by
  simp only [adaptive,finished v ok,ite_self]

theorem fits {len : Nat} (ok : len ≤ 32768) : useTable 8192 len ↔ 18 ≤ len := by
  rw [policy,crossover]
  simp [storage ok]

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
