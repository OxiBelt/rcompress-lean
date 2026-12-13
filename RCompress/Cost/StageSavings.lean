import RCompress.Formats.Brotli.Staged.StageCoding
import RCompress.Cost.StageCompare

namespace RCompress.Brotli.Staged
open Wire

theorem cheaper {flag : Bool} {data : Categories × Coding}
    (prior : List Bits) (last : Bits) (pos : 0 < last.length)
    (ok : (coding flag).accepts data (prior.flatten++last)) :
    let a := (read flag (prior++[last])).stats.saved
    let b := (Script.drive (Limit.ceiling flag) (Script.whole (coding flag)) (prior++[last])).stats.saved
    a ≤ b ∧ (width flag ≤ prior.flatten.length → a < b) := by
  have result := (model flag).vsWhole (Limit.safe flag) prior last pos ok
  have := floor flag
  exact ⟨result.1,fun lo => result.2 lo (by omega)⟩

end RCompress.Brotli.Staged
