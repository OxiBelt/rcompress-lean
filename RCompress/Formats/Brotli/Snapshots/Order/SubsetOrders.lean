import RCompress.Formats.Brotli.Snapshots.Order.OptimalExtension
import RCompress.Formats.Brotli.Snapshots.Order.EarlierSubset

namespace RCompress.Brotli.Snapshots.OrderDP

abbrev Grid := Array Cell

def read (a : Grid) (i : Nat) := a[i]?.getD ⟨0,[]⟩

def compute (n : Nat) (gain : Reward) (a : Grid) (m : Nat) :=
  extend (gain m) (members n m) (fun i => read a (drop m i))

def fill (n : Nat) (gain : Reward) (k : Nat) : Grid :=
  (List.range k).foldl (fun a m => a.push (compute n gain a m)) #[]

def solution (n : Nat) (gain : Reward) :=
  read (fill n gain (2^n)) (2^n-1)

def solve (n : Nat) (gain : Reward) := (solution n gain).rev.reverse

variable {n m : Nat} {gain : Reward}

theorem grow (n : Nat) (gain : Reward) (k : Nat) :
    fill n gain (k+1) = (fill n gain k).push (compute n gain (fill n gain k) k) := by
  simp [fill,List.range_succ]

theorem dimension (n : Nat) (gain : Reward) (k : Nat) : (fill n gain k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [grow,Array.size_push,ih]

theorem entry {k : Nat} (h : m < k) :
    read (fill n gain k) m = compute n gain (fill n gain m) m := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [read,grow,Array.getElem?_push,dimension]
    split
    next eq => subst k;rfl
    next => exact ih (by omega)

theorem solved (small : m < 2^n) :
    Best gain (members n m) (compute n gain (fill n gain m) m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [compute]
    have history (i) (mem : i ∈ members n m) :
        Best gain ((members n m).erase i) (read (fill n gain m) (drop m i)) := by
      obtain ⟨less,eq⟩ := earlier mem
      rw [←eq,entry less]
      exact ih _ less (by omega)
    have ans := step history
    rw [decoded small] at ans
    exact ans

theorem optimum (n : Nat) (gain : Reward) :
    (solve n gain).Perm (List.range n) ∧
    (solution n gain).total = objective gain (solve n gain) ∧
    ∀ order, order.Perm (List.range n) → objective gain order ≤ (solution n gain).total := by
  have lo : 2^n-1 < 2^n := by have := Nat.two_pow_pos n;omega
  have opt : Best gain (List.range n) (solution n gain) := by
    rw [solution,entry lo,←top n]
    exact solved lo
  exact optimal opt

end RCompress.Brotli.Snapshots.OrderDP
