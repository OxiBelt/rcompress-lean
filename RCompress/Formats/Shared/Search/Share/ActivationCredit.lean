import RCompress.Formats.Shared.Search.Share.BeforeOpening

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

namespace Tariff

def credit (t : Tariff) (j : Job) := t.localFee j - t.bill j .project

def gain (t : Tariff) (js : List Job) := fee t.credit js

theorem add (t : Tariff) (js : List Job) :
    t.total js t.closed = t.total js t.enabled + t.gain js := by
  simp only [total,gain,fee,price,cheapest]
  rw [← Length.addColumns]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [credit];omega

theorem credit_iff (t : Tariff) (j : Job) :
    0 < t.credit j ↔ t.enabled j = .project := by rw [selects,credit];omega

theorem gain_iff (t : Tariff) (js : List Job) :
    0 < t.gain js ↔ active t.enabled js := by
  rw [uses]
  induction js with
  | nil => simp [gain,fee]
  | cons j js ih =>
    have h := t.credit_iff j
    simp only [gain,fee,List.map_cons,List.sum_cons] at ih ⊢
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [← h,← ih]
    omega

theorem monotone (t : Tariff) (js : List Job) (a b : Selection)
    (compare : ∀ j ∈ js, t.bill j (a j) ≤ t.bill j (b j)) :
    t.total js a ≤ t.total js b := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp compare
    simp only [total,fee,List.map_cons,List.sum_cons]
    exact Nat.add_le_add one (ih rest)

theorem noSetup (t : Tariff) (js : List Job) (sel : Selection) (inactive : ¬active sel js) :
    t.total js t.closed ≤ t.total js sel := by
  apply t.monotone
  intro j mem
  exact t.closedBest j _ (fun use => inactive (uses.mpr ⟨j,mem,use⟩))

theorem withSetup (t : Tariff) (js : List Job) (sel : Selection) :
    t.total js t.enabled ≤ t.total js sel :=
  t.monotone js _ _ (fun j _ => t.enabledBest j _)

end Tariff

end Pricing

end RCompress.Shared.Search.Share
