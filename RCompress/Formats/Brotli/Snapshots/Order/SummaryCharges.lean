import RCompress.Formats.Brotli.Snapshots.Order.SupportLoads

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- Differential support-construction costs. Common rank, solve and emit work is excluded. -/
structure Bill where
  ordinals : Nat
  reads : Nat
  writes : Nat
  storage : Nat
  deriving BEq, Repr

def Bill.traffic (b : Bill) := b.ordinals + b.reads + b.writes

def plainCost (len : Nat) : Bill :=
  ⟨budget len * len,0,0,0⟩

def rollingCost (len : Nat) : Bill :=
  let g := Page.amount 8 len
  let d := (budget len).log2
  ⟨len,2*g*d + requests len,g*(d+1),2*g⟩

theorem compact (len : Nat) :
    (rollingCost len).traffic =
      len + Page.amount 8 len * (3*(budget len).log2+1) + requests len := by
  simp only [Bill.traffic,rollingCost,Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_assoc,Nat.mul_left_comm (Page.amount 8 len) 3]
  omega

theorem bitsBound (m : Nat) : Narrow.space m ≤ m := Narrow.space_iff.mpr (Nat.lt_two_pow_self)

theorem logBound (m : Nat) (pos : 0 < m) : m.log2 < m :=
  (Nat.log2_lt (by omega : m ≠ 0)).mpr Nat.lt_two_pow_self

theorem initialGroups {len : Nat} (pos : 0 < len) :
    Page.amount 8 len = budget len+1 := by
  simp [Page.amount,budget,Nat.ne_of_gt pos]

theorem actual (v : Policy) {n : Nat} {xs : List Nat} (ok : Scope n xs) :
    let a := complete v n xs
    let bill := rollingCost xs.length
    bill.ordinals = xs.length ∧ bill.storage = 2*a.table.masks.size ∧
    bill.reads = 2*a.table.masks.size*a.doubles + requests xs.length ∧
    bill.writes = a.table.masks.size*(a.doubles+1) := by
  simp only [complete,rollingCost,residentSize v ok,stages v ok,groups,and_self]

theorem storage {len : Nat} (limit : len ≤ 32768) : (rollingCost len).storage ≤ 8192 := by
  have h : Page.amount 8 len ≤ 4096 := (Page.minimal (by decide : 0 < 8)).mpr limit
  simp only [rollingCost];omega

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
