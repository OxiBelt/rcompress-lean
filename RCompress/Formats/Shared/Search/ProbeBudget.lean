import RCompress.Formats.Shared.Search.StaticMinimum
import RCompress.Formats.Shared.Compile

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

/-- Charge abstract directory queries after construction. This is the
    budget for asking every class, before filtering by affix and extent. -/
def probes (w : Nat) (j : Job) : Side → Nat
  | .words => w
  | .transforms => j.rows.length

def budget (w : Nat) (rule : Policy) (js : List Job) :=
  (js.map fun j => probes w j (rule w j)).sum

theorem onePrice (w : Nat) (j : Job) :
    probes w j (fewer w j) = min w j.rows.length := by
  rw [fewer];split <;> simp [probes] <;> omega

theorem lower (w : Nat) (rule : Policy) (js : List Job) :
    budget w fewer js ≤ budget w rule js := by
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    simp only [budget,List.map_cons,List.sum_cons,onePrice] at ih ⊢
    apply Nat.add_le_add _ ih
    cases rule w j <;> simp [probes] <;> omega

theorem cap (w : Nat) (js : List Job) :
    budget w fewer js ≤ min (w*js.length) (rowCount js) := by
  induction js with
  | nil => simp [budget,rowCount]
  | cons j js ih =>
    simp only [budget,List.map_cons,List.sum_cons,rowCount,List.length_cons,onePrice,
      Nat.mul_succ] at ih ⊢
    omega

theorem ceiling (w : Nat) (ts : Array Transform) :
    budget w fewer (jobs ts) ≤ ts.size := by
  have limit := cap w (jobs ts)
  rw [count] at limit
  omega

def visits (w : Nat) (rule : Policy) (js : List Job) (out : Bytes) :=
  budget w rule (js.filter fun j => (peel j.shape.lead j.shape.trail out).isSome)

theorem pruned (w : Nat) (ts : Array Transform) (out : Bytes) :
    visits w fewer (jobs ts) out ≤ ts.size := by
  suffices ∀ js, visits w fewer js out ≤ budget w fewer js from
    Nat.le_trans (this _) (ceiling w _)
  intro js
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    unfold visits budget at ih ⊢
    rw [List.filter_cons];split <;>
      simp only [List.map_cons,List.sum_cons] <;> omega

theorem maxProbes (w : Nat) {d : Dictionary} (good : wellFormed d) (out : Bytes) :
    visits w fewer (jobs d.transforms) out ≤ 255 :=
  Nat.le_trans (pruned ..) good.2.2.1

end RCompress.Shared.Search
