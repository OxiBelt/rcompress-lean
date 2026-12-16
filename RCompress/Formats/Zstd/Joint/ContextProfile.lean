import RCompress.Formats.Zstd.Joint.ContextSolver
import RCompress.Algorithms.Waves.PreferenceTrace

namespace RCompress.Zstd.Joined.Stored.Compact.Law
open LZ LZ.Wave Joint

def Prices (r : Request) (p : Price) :=
  ∃ q, Attained (program r).tariff r.work.routes r.width r.work.cap q ∧
    (q.1/8,q.2) = p

variable {r : Request} {xs : List (Solution Position Unit)} {p : Price}

theorem rounding (ok : Answer (program r).tariff r.work.routes r.width r.work.cap xs) :
    p ∈ (frontier xs).map view ↔ Project.Minimal (Prices r) p := by
  apply Project.exact
  · exact fun x h => ⟨_,(ok.valid _ h).attained,rfl⟩
  · rintro _ ⟨q,att,rfl⟩
    obtain ⟨y,hit,low⟩ := ok.covers q att
    exact ⟨_,hit,Nat.div_le_div_right low.1,low.2⟩

theorem same_prices (s t : Law) (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    p ∈ (s.search r).map view ↔ p ∈ (t.search r).map view :=
  (rounding (s.answer wide small)).trans (rounding (t.answer wide small)).symm

theorem reference (s : Law) (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    p ∈ (s.search r).map view ↔ p ∈ (frontier (filtered r)).map view :=
  (rounding (s.answer wide small)).trans (rounding (selected wide)).symm

theorem size (s : Law) (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    (s.search r).length ≤ r.source.length+1 :=
  Nat.le_trans (Preference.length ..) ((s.answer wide small).size r.work.sound)

end RCompress.Zstd.Joined.Stored.Compact.Law
