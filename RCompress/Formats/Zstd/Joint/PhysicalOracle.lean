import RCompress.Formats.Zstd.Joint.StoredSearch
import RCompress.Algorithms.Waves.DirectOracle

namespace RCompress.Zstd.Joined.Stored.Product
open LZ LZ.Wave LZ.Wave.Joint

/-- Enumerate every parse, each allowed rewrite and each legal execution
    partition. The wire bytes are priced directly from the serializer. -/
def all (r : Request) : List Price :=
  (LZ.enumerate Group.limits [] r.source).flatMap fun ts =>
    let bytes := (body ts).length
    (Rebase.routes r.work.cap ts [Direct.mode r.width]).map fun tasks =>
      (bytes,tasks.length)

def reference (r : Request) := Joint.Oracle.pareto (all r)

variable {r : Request} {p : Price}

theorem realizes : p ∈ all r ↔ Physical r p := by
  rw [all,List.mem_flatMap]
  constructor
  · rintro ⟨ts,hit,mem⟩
    obtain ⟨tasks,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ops,ok,plan⟩ := Rebase.routes_iff.mp seen
    exact ⟨_,LZ.mem_enumerate.mp hit,rfl,_,ok,_,plan,rfl⟩
  · rintro ⟨ts,legal,size,ops,ok,tasks,plan,n⟩
    exact ⟨_,LZ.mem_enumerate.mpr legal,List.mem_map.mpr
      ⟨tasks,Rebase.routes_iff.mpr ⟨_,ok,plan⟩,Prod.ext size n⟩⟩

theorem exact : p ∈ reference r ↔ Project.Minimal (Physical r) p := by
  simp only [reference,Joint.Oracle.undominated,realizes,Project.Minimal]

theorem agrees (small : r.source.length ≤ 131072) (wide : 0 < r.width) (deep : r.work.Full) :
    p ∈ (solve r).map view ↔ p ∈ reference r :=
  (complete small wide deep).trans exact.symm

end RCompress.Zstd.Joined.Stored.Product
