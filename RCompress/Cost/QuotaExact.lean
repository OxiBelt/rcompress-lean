import RCompress.Algorithms.PullGrid
import RCompress.Spec.PullSchedule

namespace RCompress.Brotli.Rolling.Source
open Pull

theorem possible (s : Source) (q b : Nat) :
    (∃ qs : List Nat, qs.length = b ∧ (∀ z ∈ qs, z ≤ q) ∧ s.deliver 0 qs = (s.bytes,s.size))
      ↔ Fits s.size q b := by
  rw [realizable]
  constructor
  · rintro ⟨qs,len,lim,done⟩
    rw [prefixEq _ _ (Nat.zero_le _)] at done
    have eq := (Prod.mk.inj done).2
    exact ⟨qs,len,by omega,lim⟩
  · rintro ⟨qs,len,enough,lim⟩
    exact ⟨qs,len,lim,complete _ _ enough⟩

theorem fullBlock : (Pull.generate 16777216).length = 8191 := by
  rw [count (by decide : 0 < 16777216)]
  decide +kernel

end RCompress.Brotli.Rolling.Source
