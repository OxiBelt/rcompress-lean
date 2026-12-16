import RCompress.Formats.Zstd.Reverse.AfterSelection
import RCompress.Formats.Zstd.Reverse.TenBytes

namespace RCompress.Zstd.Backward.Post
open LZ Wave Wave.Joint RCompress.Zstd.Joined

/-- All aliases and all legal schedules may be considered anew,
    provided the original parse survived explicit Pareto filtering. -/
def Repriced (r : Joined.Request) (p : Price) :=
  ∃ ts, Selected r ts ∧ ∃ vs t, Realizes initial (asks 0 ts) vs t ∧
    (Search.serialize ts vs).length = p.1 ∧ Scheduled r ts p.2

def repriced (r : Joined.Request) (ts : List Token) :=
  (assignments initial (asks 0 ts)).map fun z =>
    (Floor.measure ts z.1,cost r ts)

def offers (r : Joined.Request) := (keep r).flatMap (repriced r)

def frontierAfter (r : Joined.Request) := Joint.Oracle.pareto (offers r)

variable {r : Joined.Request} {p : Price}

theorem sound (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : p ∈ offers r) : Repriced r p := by
  obtain ⟨ts,kept,inner⟩ := List.mem_flatMap.mp hit
  obtain ⟨⟨vs,t⟩,mem,rfl⟩ := List.mem_map.mp inner
  have ok := (retained wide small).mp kept
  have assigned := assignments_iff.mp mem
  exact ⟨ts,ok,_,_,assigned,(Floor.measured ok.1 assigned small).symm,
    minimum wide (List.mem_filter.mp kept).1⟩

theorem cover (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (ok : Repriced r p) : ∃ q ∈ offers r, Under q p := by
  obtain ⟨ts,selected,vs,t,legal,len,run⟩ := ok
  have hit := (retained wide small).mpr selected
  refine ⟨_,List.mem_flatMap.mpr
    ⟨ts,hit,List.mem_map.mpr ⟨(vs,t),assignments_iff.mpr legal,rfl⟩⟩,
    Nat.le_of_eq ((Floor.measured selected.1 legal small).trans len),?_⟩
  exact (lower wide selected.1 run).2

theorem exact (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    p ∈ frontierAfter r ↔ Project.Minimal (Repriced r) p := by
  rw [frontierAfter,Joint.Oracle.undominated]
  exact (Floor.same (base := fun q => q ∈ offers r) (more := Repriced r)
    (sound wide small) (cover wide small)).symm

theorem joint (ok : Repriced r p) :
    Search.Physical (Search.Wire.fresh r) r.work.domain p := by
  obtain ⟨ts,selected,aliases⟩ := ok
  exact ⟨_,selected.1,aliases⟩

theorem preserves (r : Joined.Request) {ts : List Token} {n : Nat}
    (selected : Selected r ts) (valid : Scheduled r ts n) :
    Repriced r ((Stored.body ts).length,n) :=
  ⟨ts,selected,_,_,Search.Compare.spell selected.1 initial 0,
    congrArg List.length (Search.Compare.stored ts),valid⟩

end RCompress.Zstd.Backward.Post
