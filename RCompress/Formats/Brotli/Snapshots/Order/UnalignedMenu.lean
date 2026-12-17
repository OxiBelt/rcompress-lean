import RCompress.Formats.Brotli.Snapshots.Order.ShortAlphabet
import RCompress.Formats.Brotli.Snapshots.Order.AlignedMenu

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

open Palette

def offer (v : Policy) (base vs : List UInt64) (u : Nat) : Option Layout :=
  if u = 0 ∨ vs.length ≤ 8*u then none
  else (fixed v u base vs).map fun row => (u,row)

def options (v : Policy) (us : List Nat) (base vs : List UInt64) : List Layout :=
  (0,Page.Ends.table 0 base vs) :: us.filterMap (offer v base vs)

def choose (v : Policy) (us : List Nat) (base vs : List UInt64) : Layout :=
  (options v us base vs).minOn (fun pair => pair.2.bytes) (by simp [options])

variable {v : Policy} {us : List Nat} {base vs : List UInt64} {a : Layout}

theorem validOption (ok : Represents base vs) (mem : a ∈ options v us base vs) :
    a.1 ∈ 0::us ∧ Minimum a.1 vs a.2 := by
  rcases List.mem_cons.mp mem with rfl|hit
  · exact ⟨List.mem_cons_self,oneTable ok⟩
  obtain ⟨u,h,found⟩ := List.mem_filterMap.mp hit
  rw [offer] at found
  split at found
  next => contradiction
  next =>
    obtain ⟨_,eq,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨List.mem_cons_of_mem _ h,built ok eq⟩

theorem known (v : Policy) (us : List Nat) (ok : Represents base vs) :
    (choose v us base vs).1 ∈ 0::us ∧
    Minimum (choose v us base vs).1 vs (choose v us base vs).2 :=
  validOption ok List.minOn_mem

theorem cheap (h : a ∈ options v us base vs) :
    (choose v us base vs).2.bytes ≤ a.2.bytes :=
  List.apply_minOn_le_of_mem (f := fun a : Layout => a.2.bytes) h

theorem global (v : Policy) (ok : Represents base vs) (small : base.length ≤ 16)
    (len : vs.length ≤ 32768) {u : Nat} (allow : u ∈ 0::us)
    {other : List UInt64} (legal : Represents other vs) :
    (choose v us base vs).2.bytes ≤ (Page.Ends.table u other vs).bytes := by
  have low : (choose v us base vs).2.bytes ≤ (Page.Ends.table 0 other vs).bytes :=
    Nat.le_trans (cheap List.mem_cons_self) ((oneTable ok).2 other legal)
  rcases List.mem_cons.mp allow with rfl|h
  · exact low
  by_cases zero : u = 0
  · subst u;exact low
  by_cases span : vs.length ≤ 8*u
  · exact Nat.le_trans low (unpaged span)
  obtain ⟨row,got⟩ := existsFixed v u small len
  have mem : (u,row) ∈ options v us base vs := by
    apply List.mem_cons_of_mem
    exact List.mem_filterMap.mpr ⟨u,h,by simp [offer,zero,span,got]⟩
  exact Nat.le_trans (cheap mem) (fixedPrice ok got legal)

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
