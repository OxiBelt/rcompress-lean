import RCompress.Formats.Shared.Search.Share.ActivationCredit

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

namespace Tariff

/-- On exact ties, avoid opening the shared table. -/
def decideFamily (t : Tariff) (js : List Job) : Selection :=
  if t.setup < t.gain js then t.enabled else t.closed

theorem activates (t : Tariff) (js : List Job) :
    active (t.decideFamily js) js ↔ t.setup < t.gain js := by
  rw [decideFamily]
  split
  next yes => exact iff_of_true ((t.gain_iff js).mp (by omega)) yes
  next no => exact iff_of_false (t.off js) no

theorem formula (t : Tariff) (js : List Job) :
    t.cost js (t.decideFamily js) =
      min (t.total js t.closed) (t.total js t.enabled+t.setup) := by
  have eq := t.add js
  rw [cost]
  by_cases save : t.setup < t.gain js
  · rw [ite_eq_left ((activates ..).mpr save),decideFamily,ite_eq_left save];omega
  · rw [ite_eq_right (fun active => save ((activates ..).mp active)),decideFamily,
      ite_eq_right save];omega

theorem saving (t : Tariff) (js : List Job) :
    t.cost js (t.decideFamily js) + (t.gain js-t.setup) = t.total js t.closed := by
  rw [formula]
  have := t.add js
  omega

theorem optimal (t : Tariff) (js : List Job) (sel : Selection) :
    t.cost js (t.decideFamily js) ≤ t.cost js sel := by
  rw [formula,cost]
  split
  next => have := t.withSetup js sel;omega
  next h => have := t.noSetup js sel h;omega

theorem forced (t : Tariff) (js : List Job) (sel : Selection)
    (best : t.cost js sel ≤ t.cost js (t.decideFamily js)) :
    (t.setup < t.gain js → active sel js) ∧ (t.gain js < t.setup → ¬active sel js) := by
  have h := t.add js
  rw [formula,cost] at best
  constructor
  · intro lt
    by_cases used : active sel js
    · exact used
    rw [ite_eq_right used] at best
    have := t.noSetup js sel used
    omega
  · intro lt used
    rw [ite_eq_left used] at best
    have := t.withSetup js sel
    omega

theorem ties (t : Tariff) (js : List Job) (equal : t.gain js = t.setup)
    (positive : 0 < t.setup) :
    active t.enabled js ∧ ¬active (t.decideFamily js) js ∧
      t.cost js t.enabled = t.cost js (t.decideFamily js) := by
  have yes := (t.gain_iff js).mp (by omega)
  refine ⟨yes,fun h => ?_,?_⟩
  · have := (t.activates js).mp h
    omega
  · rw [formula,cost,ite_eq_left yes]
    have := t.add js
    omega

end Tariff

end Pricing

end RCompress.Shared.Search.Share
