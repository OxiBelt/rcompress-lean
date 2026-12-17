import RCompress.Formats.Shared.Search.Trade.StorageSelection

namespace RCompress.Shared.Search.Trade
open Brotli Share

def Single (js : List Job) := ∀ j ∈ js, j.rows.length = 1

instance (js : List Job) : Decidable (Single js) := by unfold Single;infer_instance

def endpoint (allow : Bool) : Path := if allow then .project else .scan

variable {w n : Nat} {targets : List Bytes} {f : Family} {j : Job}

theorem singleItem (one : j.rows.length = 1) {allow : Bool} {p : Path}
    (legal : allow = true ∨ p ≠ .project) :
    let t := model w n targets f
    (t.item j (endpoint allow)).Fits (t.item j p) := by
  simp only [model]
  split
  · exact Bill.Fits.refl _
  next live =>
    have W : 1 ≤ w := by omega
    have enough := Nat.mul_le_mul_right (Pricing.demand n targets j) W
    cases allow <;> cases p <;> simp [endpoint,one,Bill.Fits] at legal ⊢ <;> omega

def extreme (t : Rate) (allow : Bool) (js : List Job) : Point :=
  ⟨variableCost t (fun _ => endpoint allow) js,js.map (fun j => (j,endpoint allow))⟩

theorem present (t : Rate) (allow : Bool) (js : List Job) :
    (rows t allow js).Has (extreme t allow js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h : (alternatives t allow j).Has (lone t j (endpoint allow)) := by
      apply alternatives_iff.mpr
      exact ⟨_,by cases allow <;> decide,rfl⟩
    exact ⟨_,_,h,ih,rfl⟩

theorem singleCost {js : List Job} (one : Single js) {allow : Bool} {a : Point}
    (hit : (rows (model w n targets f) allow js).Has a) :
    (extreme (model w n targets f) allow js).bill.Fits a.bill := by
  induction js generalizing a with
  | nil =>
    change a = ⟨.zero,[]⟩ at hit
    subst a
    exact Bill.Fits.refl _
  | cons j js ih =>
    obtain ⟨x,y,head,tail,rfl⟩ := hit
    obtain ⟨p,ok,rfl⟩ := alternatives_iff.mp head
    have low := ih (fun e h => one _ (List.mem_cons_of_mem _ h)) tail
    have h := singleItem (w := w) (n := n) (targets := targets) (f := f)
      (one j List.mem_cons_self) ok
    exact h.add low

end RCompress.Shared.Search.Trade
