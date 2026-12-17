import RCompress.Formats.Brotli.Snapshots.Pages.BitSlabs

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

structure Index where
  records : Narrow.Flat
  period : Nat
  count : Nat

def store (p : Nat) (xs : List Nat) : Option Index :=
  if p = 0 then none
  else (Narrow.flatten (slabs p xs)).map fun a => ⟨a,p,xs.length⟩

def Index.get (idx : Index) (i : Nat) : Option Nat :=
  if i < idx.count then
    some (idx.records.lookup (i/idx.period) (i%idx.period))
  else none

def Index.bytes (idx : Index) := idx.records.directory.size+idx.records.data.size

theorem success {p : Nat} (pos : 0 < p) {xs : List Nat}
    (small : ∀ x ∈ xs, x < 256) (bound : xs.length < 65536) :
    ∃ a, store p xs = some a := by
  obtain ⟨flat,h⟩ := admitted pos small bound
  exact ⟨⟨flat,p,xs.length⟩,by simp [store,Nat.ne_of_gt pos,h]⟩

variable {xs : List Nat} {p : Nat} {idx : Index}

theorem split (h : store p xs = some idx) :
    0 < p ∧ idx.period = p ∧ idx.count = xs.length ∧
    Narrow.flatten (slabs p xs) = some idx.records := by
  rw [store] at h
  split at h
  · contradiction
  next ne =>
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by omega,rfl,rfl,e⟩

theorem read (h : store p xs = some idx) (i : Nat) : idx.get i = xs[i]? := by
  obtain ⟨pos,period,count,packed⟩ := split h
  rw [Index.get,period,count]
  split
  next hit =>
    have entry := atPage (valid hit p)
    have part : (slabs p xs)[i/p]? = some (compress (chunk xs.toArray p (i/p))) := by
      rw [slabs,List.getElem?_map,entry];rfl
    have direct := atWord pos i xs
    rw [List.getElem?_eq_getElem hit] at direct
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp direct
    rw [Narrow.recover packed part (room lt),Narrow.at_index lt,e,
      List.getElem?_eq_getElem hit]
  next miss => exact (List.getElem?_eq_none (Nat.le_of_not_gt miss)).symm

def price (p : Nat) (xs : List Nat) :=
  3*amount p xs.length+((splitRows p xs).map charge).sum

theorem exactCost (h : store p xs = some idx) : idx.bytes = price p xs := by
  have packed := (split h).2.2.2
  rw [Narrow.flatten] at packed
  split at packed
  · obtain ⟨dir,m,n⟩ := idx
    injection packed with e
    dsimp only at e
    subst dir
    simp only [Index.bytes,List.size_toArray,length_addresses,slabs,List.length_map,
      count,payload,price]
  · contradiction

end RCompress.Brotli.Snapshots.Page
