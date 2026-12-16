import RCompress.Formats.Zstd.Joint.IssueRegret

namespace RCompress.Zstd.Joined.Stored.Gap
open LZ Wave Joint Stored.Wire

def reduced (r : Request) (xs : List Old) := Project.prune id (choices r xs)
def shift (p : Price) : Price := (6+p.1,p.2)
def whole (r : Request) (xs : List Old) := (reduced r xs).map shift

variable {r : Request} {xs : List Old} {p : Price}

theorem exact (wide : 0 < r.width) (tiny : r.source.length ≤ 38)
    (ok : Answer machine.tariff r.work.domain r.width r.work.cap xs) :
    p ∈ reduced r xs ↔ Project.Minimal (Available r) p := by
  have small : r.source.length ≤ 131072 := by omega
  have covers (q : Price) (a : Available r q) : ∃ x ∈ choices r xs, Under (id x) q := by
    obtain ⟨x,hit,low⟩ := bounded wide small ok _ a
    rw [(interval _).mpr tiny] at low
    exact ⟨_,hit,low⟩
  have result := Project.exact (p := p) id (fun _ hit => real wide small ok hit) covers
  rwa [List.map_id] at result

theorem frames (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (ok : Answer machine.tariff r.work.domain r.width r.work.cap xs)
    (actual : FramePrice r p) :
    ∃ y ∈ whole r xs, Approx (penalty r.source.length) y p := by
  obtain ⟨q,possible,rfl⟩ := actual
  obtain ⟨x,hit,le,issues⟩ := bounded wide small ok _ possible
  obtain ⟨y,mem,first,second⟩ := ((Project.order id).basic (choices r xs)).covers x hit
  change y.1 ≤ x.1 at first
  refine ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,?_,Nat.le_trans second issues⟩
  show 6+y.1 ≤ 6+q.1+_
  omega

theorem equal_frames (wide : 0 < r.width) (tiny : r.source.length ≤ 38)
    (ok : Answer machine.tariff r.work.domain r.width r.work.cap xs)
    (s : Provider) (deep : r.work.Full) :
    p ∈ whole r xs ↔ p ∈ (options s r).map (framed r) := by
  have equivalence (q : Price) : q ∈ reduced r xs ↔ q ∈ (options s r).map (fee r) :=
    (exact wide tiny ok).trans (Wire.frontier wide (by omega) deep).symm
  have shift_eq : framed r = shift ∘ fee r := rfl
  rw [whole,shift_eq,← List.map_map,List.mem_map,List.mem_map]
  simp only [equivalence]

end RCompress.Zstd.Joined.Stored.Gap
