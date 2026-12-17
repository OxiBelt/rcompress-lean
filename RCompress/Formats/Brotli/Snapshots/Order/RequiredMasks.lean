import RCompress.Formats.Brotli.Snapshots.Order.CountingStep

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

structure Counter (α : Type) where
  put : Nat → α
  get : α → Nat

def natural : Counter Nat := ⟨id,id⟩

namespace Counter
variable {α : Type} (c : Counter α)

def Exact (limit : Nat) : Prop := ∀ x, x ≤ limit → c.get (c.put x) = x

def bump (a : Array α) (m : Nat) : Array α :=
  a.modify m (fun v => c.put (c.get v + 1))

def histogram (n : Nat) (xs : List Nat) :=
  xs.foldl c.bump (Array.replicate (2^n) (c.put 0))

def Layer (xs : List Nat) (n k : Nat) (a : Array α) : Prop :=
  a.size = 2^n ∧ ∀ m, m < 2^n → a[m]? = some (c.put (count xs k m))

variable {c} {m n q l : Nat} {xs : List Nat} {a : Array α}

theorem scatterSize (c : Counter α) (a : Array α) (xs : List Nat) :
    (xs.foldl c.bump a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih => rw [List.foldl_cons,ih,bump,Array.size_modify]

theorem scatter (safe : c.Exact l) (room : q+xs.length ≤ l)
    (start : a[m]? = some (c.put q)) :
    (xs.foldl c.bump a)[m]? = some (c.put (q+xs.count m)) := by
  induction xs generalizing a q with
  | nil => simp [start]
  | cons x xs ih =>
    rw [List.length_cons] at room
    rw [List.foldl_cons,List.count_cons]
    by_cases h : x = m
    · subst x
      have b : (c.bump a m)[m]? = some (c.put (q+1)) := by
        simp [bump,Array.getElem?_modify,start,safe q (by omega)]
      rw [ih (by omega : q+1+xs.length ≤ l) b,ite_eq_left (by simp : (m == m) = true)]
      congr 2;omega
    · have b : (c.bump a x)[m]? = some (c.put q) := by simp [bump,Array.getElem?_modify,h,start]
      simpa [h] using ih (by omega : q+xs.length ≤ l) b

theorem scattered (safe : c.Exact xs.length) (n : Nat) :
    c.Layer xs n 0 (c.histogram n xs) := by
  refine ⟨by rw [histogram,scatterSize,Array.size_replicate],?_⟩
  intro m hm
  rw [histogram,base,scatter (q := 0) safe (by simp) (by simp [hm]),Nat.zero_add]

end Counter

theorem unbounded (l : Nat) : natural.Exact l := fun _ _ => rfl

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
