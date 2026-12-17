import RCompress.Formats.Shared.Search.WordDriven
import RCompress.Formats.Shared.Search.OriginRequest

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

open Std
abbrev WordTable := Directory Key

def Bank.Uniform (b : Bank) (n : Nat) := ∀ i < b.size, (b.word i).length = n

def Bank.entries (b : Bank) (f : Family) :=
  (List.range b.size).map fun i => (f.source (b.word i),i)

def Bank.compile (b : Bank) (f : Family) : WordTable := Directory.build (b.entries f)

theorem Bank.locations (b : Bank) (f : Family) (k : Key) (i : Nat) :
    (k,i) ∈ b.entries f ↔ i < b.size ∧ f.source (b.word i) = k := by
  simp [entries]

theorem Bank.wordMinimum (b : Bank) (f : Family) (p : Parameter) (core : Bytes) :
    Minimum (b.compile f)[request (f.target core) p]?
      (fun i => i < b.size ∧ (f.op p).run (b.word i) = core) := by
  have exact := Directory.best (b.entries f) (request (f.target core) p)
  simpa only [Minimum,compile,locations,inverseLookup] using exact

theorem Bank.count (b : Bank) (f : Family) : (b.compile f).size ≤ b.size := by
  simpa only [compile,entries,List.length_map,List.length_range] using Directory.bound (b.entries f)

theorem stored {n : Nat} {b : Bank} {f : Family} (h : b.Uniform n) (k : Key)
    (mem : k ∈ HashMap.keys (b.compile f)) : k.1.length = f.extent n ∧ k.2 < 2097152 := by
  obtain ⟨i,v⟩ := (Directory.keys ..).mp mem
  obtain ⟨low,rfl⟩ := (Bank.locations ..).mp v
  have e := sourceExtent f (b.word i)
  rw [h i low] at e
  exact e

def footprint (t : WordTable) := ((HashMap.keys t).map (fun k => k.1.length)).sum

theorem payload {b : Bank} {n : Nat} (ok : b.Uniform n) (f : Family) :
    footprint (b.compile f) = (b.compile f).size * f.extent n ∧
    footprint (b.compile f) ≤ b.size*n := by
  have eq (ks : List Key) (sub : ks ⊆ HashMap.keys (b.compile f)) :
      (ks.map (fun k => k.1.length)).sum = ks.length * f.extent n := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
        (stored ok k (sub List.mem_cons_self)).1,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),
        Nat.add_comm]
  have e := eq _ (List.Subset.refl _)
  rw [HashMap.length_keys] at e
  have hi : f.extent n ≤ n := by
    unfold Family.extent;split <;> omega
  rw [footprint,e]
  exact ⟨rfl,Nat.mul_le_mul (b.count f) hi⟩

end RCompress.Shared.Search
