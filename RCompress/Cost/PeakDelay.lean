import RCompress.Core.ReadLimit
import RCompress.Cost.NarrowPeak

namespace RCompress.Brotli.Limit
open Wire

theorem safe (flag : Bool) : (coding flag).Bounded (ceiling flag) := by
  rintro ⟨s,c⟩ bs accepted
  simpa using (read (Grammar.run_append _ accepted [])).1

theorem profile : (Bounded.codingAt 31 true).Bounded (budget 544) := by
  rintro ⟨s,c⟩ bs accepted
  simpa using narrowSize (Grammar.run_append _ accepted [])

theorem ordinaryOrExtended (flag : Bool) (cap : Nat) :
    (∀ bs, (coding flag).Extendible bs → bs.length < cap) ↔ ceiling flag ≤ cap :=
  Grammar.optimal (safe flag) ⟨_,_,(Peak.largest flag).1,Peak.headerSize (Peak.widest flag)⟩ cap

theorem restricted (cap : Nat) :
    (∀ bs, (Bounded.codingAt 31 true).Extendible bs → bs.length < cap) ↔ budget 544 ≤ cap :=
  Grammar.optimal profile ⟨_,_,Peak.sharp31.1,Peak.headerSize Peak.narrow⟩ cap

theorem prefixBound {n : Nat} (range : n ≤ 2048) (pos : 0 < n) :
    (prefixCode n).Bounded (allowance n) := by
  intro c bs ok
  simpa using (unrestricted range pos (Grammar.run_append _ ok [])).1

theorem description {n : Nat} (range : n ≤ 2048) (pos : 2 ≤ n) (budget : Nat) :
    (∀ bs, (prefixCode n).Extendible bs → bs.length < budget) ↔ allowance n ≤ budget := by
  obtain ⟨_,_,ok,_,len,_⟩ := Peak.maximum pos (Nat.le_refl _) range
  exact Grammar.optimal (prefixBound range (by omega)) ⟨_,_,ok,len⟩ _

end RCompress.Brotli.Limit
