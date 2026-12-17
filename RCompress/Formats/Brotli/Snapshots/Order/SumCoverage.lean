import RCompress.Formats.Brotli.Snapshots.Order.WidthTransform

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

namespace Counter
variable {α : Type} (c : Counter α)

abbrev Pass (α : Type) := Array α → Nat → Array α

def Propagates (update : Pass α) : Prop :=
  ∀ {xs : List Nat} {a : Array α} {n k : Nat}, c.Exact xs.length →
    c.Layer xs n k a → c.Layer xs n (k+1) (update a k)

def sweep (update : Pass α) (n : Nat) (xs : List Nat) (k : Nat) :=
  (List.range k).foldl update (c.histogram n xs)

def gatherAll (n : Nat) (xs : List Nat) := c.sweep c.gather n xs n

variable {c} {n m : Nat} {xs : List Nat} {update : Pass α} {a : Array α}

theorem sweepLayer (oneStep : c.Propagates update) (safe : c.Exact xs.length) (n k : Nat) :
    c.Layer xs n k (c.sweep update n xs k) := by
  induction k with
  | zero => exact scattered safe n
  | succ k ih =>
    rw [sweep,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact oneStep safe ih

theorem complete (safe : c.Exact xs.length) (core : c.Layer xs n n a)
    (bound : ∀ x ∈ xs, x < 2^n) (low : m < 2^n) :
    c.read a m = xs.countP (fun v => contains v m) := by
  rw [readLayer safe core low,total bound low]

theorem parallel (safe : c.Exact xs.length) (bound : ∀ x ∈ xs, x < 2^n) (low : m < 2^n) :
    c.read (c.gatherAll n xs) m = xs.countP (fun v => contains v m) :=
  complete safe (sweepLayer (update := c.gather) (fun h p => gathered h p) safe n n) bound low

theorem agrees (u v : Pass α) (hu : c.Propagates u) (hv : c.Propagates v)
    (safe : c.Exact xs.length) (n k : Nat) :
    c.sweep u n xs k = c.sweep v n xs k := by
  have l := sweepLayer hu safe n k
  have r := sweepLayer hv safe n k
  apply Array.ext_getElem?
  intro i
  by_cases low : i < 2^n
  · rw [l.2 i low,r.2 i low]
  · rw [Array.getElem?_eq_none (by rw [l.1];omega),Array.getElem?_eq_none (by rw [r.1];omega)]

end Counter

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
