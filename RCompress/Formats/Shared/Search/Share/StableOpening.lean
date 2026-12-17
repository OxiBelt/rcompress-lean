import RCompress.Formats.Shared.Search.Share.SharedInterval

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

namespace Tariff

def keepTie (t : Tariff) (js : List Job) : Selection :=
  if 0 < t.gain js ∧ t.setup ≤ t.gain js then t.enabled else t.closed

theorem warm (t : Tariff) (js : List Job) :
    active (t.keepTie js) js ↔ 0 < t.gain js ∧ t.setup ≤ t.gain js := by
  rw [keepTie]
  split
  next hit => exact iff_of_true ((t.gain_iff js).mp hit.1) hit
  next no => exact iff_of_false (t.off js) no

theorem identical (t : Tariff) (js : List Job) :
    t.cost js (t.keepTie js) = t.cost js (t.decideFamily js) := by
  by_cases lower : t.setup < t.gain js
  · have go : 0 < t.gain js ∧ t.setup ≤ t.gain js := by omega
    rw [keepTie,ite_eq_left go,decideFamily,ite_eq_left lower]
  · rw [keepTie]
    split
    next hit => exact (t.ties js (by omega) (by omega)).2.2
    next => rw [decideFamily,ite_eq_right lower]

end Tariff

def sustained (w : Nat) (xs : List RowLoad) (k : Nat) :=
  0 < surplus w xs k ∧ w ≤ surplus w xs k

instance (w : Nat) (xs : List RowLoad) (k : Nat) : Decidable (sustained w xs k) := by
  unfold sustained;infer_instance

theorem emptyBank (xs : List RowLoad) (k : Nat) : surplus 0 xs k = 0 := by
  unfold surplus amount
  simp [advantage,Length.zeroColumn]

theorem stable {w a b c : Nat} {xs : List RowLoad}
    (l : a ≤ b) (h : b ≤ c) (first : sustained w xs a) (last : sustained w xs c) :
    sustained w xs b := by
  unfold sustained at *
  by_cases zero : w = 0
  · subst w;simp [emptyBank] at first
  by_cases eq : a = b
  · exact eq ▸ first
  have pos : 0 < a := by
    by_cases z : a = 0
    · subst a;simp [cold] at first
    omega
  have count : 2 ≤ b := by omega
  by_cases good : w ≤ surplus w xs b
  · exact ⟨by omega,good⟩
  · have bad := noRecovery count h (Nat.lt_of_not_ge good)
    omega

theorem bridged (k : Nat) : sustained 2 alternating k ↔ 0 < k := by
  simp only [sustained,alternating,surplus,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,amount,advantage]
  omega

end Pricing

end RCompress.Shared.Search.Share
