import RCompress.Formats.Shared.Search.LocalMembership
import RCompress.Formats.Shared.Search.ClassPartition
import RCompress.Formats.Shared.Search.SparseRanks

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

abbrev Post := Directory Mask.Code

def postings (rs : List Row) : List (Mask.Code × Nat) :=
  rs.flatMap fun r => (cells r.1).map fun q => (q,r.2)

def ranks (rs : List Row) : Post := Directory.build (postings rs)

theorem writes (rs : List Row) : (postings rs).length = 4*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [postings,List.flatMap_cons,List.length_append,List.length_map,
      (uniqueCells _).1,← postings,ih,List.length_cons]
    omega

theorem entry (rs : List Row) (m : Mask) (i : Nat) :
    (m.pack,i) ∈ postings rs ↔ ∃ p, (p,i) ∈ rs ∧ m.Allows p := by
  rw [postings,List.mem_flatMap]
  constructor
  · rintro ⟨⟨p,r⟩,mem,e⟩
    obtain ⟨q,h,eq⟩ := List.mem_map.mp e
    cases eq
    exact ⟨_,mem,(exactCells ..).mp h⟩
  · rintro ⟨p,h,v⟩
    exact ⟨(p,i),h,List.mem_map.mpr ⟨m.pack,(exactCells ..).mpr v,rfl⟩⟩

theorem rankMinimum (rs : List Row) (m : Mask) : Minimum (ranks rs)[m.pack]?
    (fun i => ∃ p, (p,i) ∈ rs ∧ m.Allows p) := by
  intro k
  rw [ranks,Directory.best (postings rs) m.pack k]
  simp only [entry]

theorem admitted (rs : List Row) (m : Mask) :
    m.pack ∈ Std.HashMap.keys (ranks rs) ↔ ∃ r ∈ rs, m.Allows r.1 := by
  rw [ranks,Directory.keys]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨p,hit,yes⟩ := (entry ..).mp h
    exact ⟨(p,i),hit,yes⟩
  · rintro ⟨⟨p,i⟩,hit,yes⟩
    exact ⟨i,(entry ..).mpr ⟨p,hit,yes⟩⟩

theorem tableExact (rs : List Row) (f : Family) (word core : Bytes) :
    Minimum (ranks rs)[(f.test word core).pack]?
      (fun i => ∃ p, (p,i) ∈ rs ∧ (f.op p).run word = core) := by
  simpa only [Family.test_iff] using rankMinimum rs (f.test word core)

theorem totalCells (rs : List Row) : (ranks rs).size ≤ 4*rs.length := by
  rw [ranks,← writes]
  exact Directory.bound _

end RCompress.Shared.Search
