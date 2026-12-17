import RCompress.Formats.Shared.Search.WordDirectory

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

def atRank (size : Nat) (table : WordTable) (s : Summary) (r : Row) :=
  table[request s r.1]?.map fun i => i+size*r.2

/-- Normalize the target at most once for all ranks in this class. -/
def byRank (size : Nat) (table : WordTable) (f : Family) (rs : List Row) (core : Bytes) :=
  let target := f.target core
  reduce rs (atRank size table target)

theorem probeSpec (b : Bank) (f : Family) (core : Bytes) (r : Row) (k : Nat) :
    Under (atRank b.size (b.compile f) (f.target core) r) k ↔
      ∃ i, (i < b.size ∧ (f.op r.1).run (b.word i) = core) ∧ b.id i r.2 ≤ k :=
  lift (b.wordMinimum f r.1 core) (fun i => b.id i r.2) (fun _ _ le => Nat.add_le_add_right le _)

theorem rankSpec (b : Bank) (f : Family) (rs : List Row) (core : Bytes) :
    Minimum (byRank b.size (b.compile f) f rs core) (Produces b f rs core) := by
  intro k
  simp only [byRank,reduce_iff,probeSpec]
  constructor
  · rintro ⟨⟨p,r⟩,mem,i,⟨lt,hit⟩,le⟩
    exact ⟨_,⟨i,lt,p,r,mem,hit,rfl⟩,le⟩
  · rintro ⟨id,⟨i,lt,p,r,mem,hit,rfl⟩,le⟩
    exact ⟨(p,r),mem,i,⟨lt,hit⟩,le⟩

theorem swap (b : Bank) (f : Family) (rs : List Row) (core : Bytes) :
    byWord b f (ranks rs) core = byRank b.size (b.compile f) f rs core :=
  (wordSpec b f rs core).same (rankSpec b f rs core)

theorem avoidScan (b : Bank) (f : Family) (rs : List Row) (core : Bytes) :
    byRank b.size (b.compile f) f rs core = product b f rs core :=
  (rankSpec b f rs core).same (productSpec b f rs core)

theorem rankDominates (b : Bank) {i r j s : Nat} (lo : i < b.size) (earlier : r < s) :
    b.id i r < b.id j s := by
  have bound := Nat.mul_le_mul_left b.size earlier
  rw [Nat.mul_succ] at bound
  unfold Bank.id
  omega

end RCompress.Shared.Search
