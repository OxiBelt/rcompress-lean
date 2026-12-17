import RCompress.Formats.Shared.Search.Share.OpenOptimum

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

abbrev Prices := Family → Tariff

def chosenFamilies (p : Prices) (js : List Job) :=
  (families js).filter fun f => decide ((p f).setup < (p f).gain (members js f))

def schedule (p : Prices) (js : List Job) : Selection :=
  let live := chosenFamilies p js
  fun j =>
    let f := j.shape.family
    if f ∈ live then (p f).enabled j else (p f).closed j

def quote (p : Prices) (js : List Job) (sel : Selection) :=
  ((families js).map fun f => (p f).cost (members js f) sel).sum

theorem chosenOn {js : List Job} {f : Family} {j : Job}
    (mem : j ∈ members js f) (p : Prices) :
    schedule p js j = (p f).decideFamily (members js f) j := by
  obtain ⟨h,eq⟩ := byKey.mp mem
  have seen := familyKey.mpr ⟨_,h,eq⟩
  simp [schedule,chosenFamilies,eq,seen,Tariff.decideFamily]
  split <;> rfl

theorem agreement {js : List Job} {a b : Selection} (t : Tariff)
    (agree : ∀ j ∈ js, a j = b j) : t.cost js a = t.cost js b := by
  have same : t.total js a = t.total js b := by
    unfold Tariff.total fee
    congr 1
    exact List.map_congr_left (fun j mem => by rw [agree j mem])
  have use : active a js ↔ active b js := by
    rw [uses,uses]
    exact exists_congr fun j => and_congr_right fun mem => by rw [agree j mem]
  simp only [Tariff.cost,same,use]

theorem groupCost (p : Prices) (js : List Job) (f : Family) :
    (p f).cost (members js f) (schedule p js) =
      min ((p f).total (members js f) (p f).closed)
        ((p f).total (members js f) (p f).enabled+(p f).setup) := by
  rw [agreement (p f) (fun j h => chosenOn h p),Tariff.formula]

theorem minimum (p : Prices) (js : List Job) (sel : Selection) :
    quote p js (schedule p js) ≤ quote p js sel := by
  unfold quote
  generalize families js = fs
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    rw [groupCost,← Tariff.formula]
    exact Tariff.optimal ..

theorem sharedBenefit (p : Prices) (js : List Job) :
    quote p js (schedule p js) +
      ((families js).map fun f => (p f).gain (members js f)-(p f).setup).sum =
        ((families js).map fun f => (p f).total (members js f) (p f).closed).sum := by
  rw [quote,← Length.addColumns]
  congr 1
  apply List.map_congr_left
  intro f _
  rw [groupCost,← Tariff.formula,Tariff.saving]

end Pricing

end RCompress.Shared.Search.Share
