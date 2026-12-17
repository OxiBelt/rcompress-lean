import RCompress.Algorithms.Reservation.ReadGrowth

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {u v : State} {s t : Resume.Stage} {bs r : Bits}

theorem Mirrors.read (ok : Mirrors q sent c u s) (bs : Bits) :
    Corresponds q sent c u (Rolling.read u bs) (Resume.read s bs) := by
  cases ok with
  | @start ctx src ext =>
    simp only [Rolling.read,Resume.read,Resume.readAt]
    cases (window ext).run bs <;> first | exact .miss | exact .step (.head (Growth.initial q _))
  | head good =>
    simp only [Rolling.read,Resume.read,Resume.readAt]
    cases header.run bs <;> first | exact .miss | exact .step (.payload good)
  | @payload _ _ e b h f kind good =>
    cases kind with
    | done => exact .step (Mirrors.close good f)
    | raw n =>
      simp only [Rolling.read,Resume.read,Resume.readAt]
      cases (alignedLiteral (8-bs.length%8) n).run bs <;>
        first | exact .miss | exact .step (Mirrors.close (good.add _) f)
    | metadata n =>
      simp only [Rolling.read,Resume.read,Resume.readAt]
      cases (alignedLiteral (8-bs.length%8) n).run bs <;>
        first | exact .miss | exact .step (Mirrors.close good f)
    | coded n =>
      simp only [Rolling.read,Resume.read,Resume.readAt]
      cases (coding e.large).run bs <;> first | exact .miss | exact .step (.body good)
  | body good => exact coded good _ _ _ _ _
  | done => exact .miss

theorem Mirrors.step (ok : Mirrors q sent c u s) (hit : Rolling.read u bs = some (v,r)) :
    ∃ t, Resume.read s bs = some (t,r) ∧ Mirrors q sent (enter q u c v) v t := by
  have agree := ok.read bs
  rw [hit] at agree
  generalize Resume.read s bs = y at agree ⊢
  cases agree with
  | step next => exact ⟨_,rfl,next⟩

theorem Mirrors.progress (ok : Mirrors q sent c u s)
    {c' : Buffer.Control} (more : Mirrors q sent c' v t) (bs r : Bits) :
    Rolling.progress u v bs r = Resume.moves s t bs r := by
  rw [Rolling.progress,Resume.moves,ok.size,more.size,ok.rank,more.rank]

end RCompress.Brotli.Growth
