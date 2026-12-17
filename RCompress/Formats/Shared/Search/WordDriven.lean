import RCompress.Formats.Shared.Search.DirectorySize

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

/-- A finite random-access word collection. Population is the radix
    of the mixed word/rank address, even when only some ranks survive. -/
structure Bank where
  size : Nat
  word : Nat → Bytes

def Bank.id (b : Bank) (i r : Nat) := i + b.size*r

def Produces (b : Bank) (f : Family) (rs : List Row) (core : Bytes) (id : Nat) :=
  ∃ i, i < b.size ∧ ∃ p r, (p,r) ∈ rs ∧ (f.op p).run (b.word i) = core ∧ b.id i r = id

def byWord (b : Bank) (f : Family) (t : Post) (core : Bytes) : Option Nat :=
  reduce (List.range b.size) fun i => t[(f.test (b.word i) core).pack]?.map (b.id i)

theorem wordSpec (b : Bank) (f : Family) (rs : List Row) (core : Bytes) :
    Minimum (byWord b f (ranks rs) core) (Produces b f rs core) := by
  intro k
  have step (i : Nat) :
      Under ((ranks rs)[(f.test (b.word i) core).pack]?.map (b.id i)) k ↔
        ∃ r, (∃ p, (p,r) ∈ rs ∧ (f.op p).run (b.word i) = core) ∧ b.id i r ≤ k :=
    lift (tableExact rs f (b.word i) core) (b.id i) (fun _ _ le => Nat.add_le_add_left (Nat.mul_le_mul_left _ le) i)
  simp only [byWord,reduce_iff,List.mem_range,step]
  constructor
  · rintro ⟨i,lt,r,⟨p,mem,hit⟩,le⟩
    exact ⟨_,⟨i,lt,p,r,mem,hit,rfl⟩,le⟩
  · rintro ⟨id,⟨i,lt,p,r,mem,hit,rfl⟩,le⟩
    exact ⟨i,lt,r,⟨p,mem,hit⟩,le⟩

def product (b : Bank) (f : Family) (rs : List Row) (core : Bytes) :=
  reduce (List.range b.size) fun i =>
    reduce rs fun z => if (f.op z.1).run (b.word i) = core then some (b.id i z.2) else none

theorem productSpec (b : Bank) (f : Family) (rs : List Row) (core : Bytes) :
    Minimum (product b f rs core) (Produces b f rs core) := by
  intro k
  simp only [product,reduce_iff,List.mem_range]
  constructor
  · rintro ⟨i,lt,⟨p,r⟩,mem,h⟩
    split at h
    next live => exact ⟨_,⟨i,lt,p,r,mem,live,rfl⟩,yes.mp h⟩
    next => exact (no h).elim
  · rintro ⟨id,⟨i,lt,p,r,mem,hit,rfl⟩,le⟩
    refine ⟨i,lt,(p,r),mem,?_⟩
    simp [hit,le]

theorem avoidProduct (b : Bank) (f : Family) (rs : List Row) (core : Bytes) :
    byWord b f (ranks rs) core = product b f rs core :=
  (wordSpec b f rs core).same (productSpec b f rs core)

end RCompress.Shared.Search
