import RCompress.Formats.Shared.Search.Trade.CostLanguage

namespace RCompress.Shared.Search.Trade
open Brotli Share

def lone (t : Rate) (j : Job) (p : Path) : Point := ⟨t.item j p,[(j,p)]⟩

def alternatives (t : Rate) (allow : Bool) (j : Job) : Space :=
  let both := Space.either (.leaf (lone t j .scan)) (.leaf (lone t j .post))
  if allow then .either both (.leaf (lone t j .project)) else both

def rows (t : Rate) (allow : Bool) : List Job → Space
  | [] => empty
  | j::js => .series (alternatives t allow j) (rows t allow js)

def Legal (allow : Bool) (sel : Selection) (js : List Job) :=
  ∀ j ∈ js, allow = true ∨ sel j ≠ .project

theorem alternatives_iff {t : Rate} {j : Job} {allow : Bool} {pt : Point} :
    (alternatives t allow j).Has pt ↔
    ∃ p, (allow = true ∨ p ≠ .project) ∧ pt = lone t j p := by
  constructor
  · cases allow <;> simp only [alternatives,↓reduceIte,Bool.false_eq_true,Space.Has]
    · rintro (rfl|rfl)
      · exact ⟨.scan,.inr (by decide),rfl⟩
      · exact ⟨.post,.inr (by decide),rfl⟩
    · rintro ((rfl|rfl)|rfl)
      all_goals exact ⟨_,.inl trivial,rfl⟩
  · rintro ⟨p,permit,rfl⟩
    cases allow <;> cases p <;> simp [alternatives,Space.Has] at *

theorem attainable (t : Rate) {allow : Bool} {sel : Selection} {js : List Job}
    (ok : Legal allow sel js) :
    ∃ p, (rows t allow js).Has p ∧ p.bill = variableCost t sel js := by
  induction js with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons j js ih =>
    obtain ⟨p,h,c⟩ := ih (fun y mem => ok _ (List.mem_cons_of_mem _ mem))
    have hit := (alternatives_iff (t := t) (j := j) (allow := allow) (pt := lone t j (sel j))).mpr
      ⟨sel j,ok _ List.mem_cons_self,rfl⟩
    exact ⟨_,⟨_,p,hit,h,rfl⟩,by simp only [variableCost,Point.join,lone,c]⟩

theorem describes {t : Rate} {allow : Bool} {js : List Job} {p : Point}
    (used : (rows t allow js).Has p) :
    p.route.map Prod.fst = js ∧ ∀ sel, Compatible p sel →
      Legal allow sel js ∧ variableCost t sel js = p.bill := by
  induction js generalizing p with
  | nil =>
    change p = ⟨.zero,[]⟩ at used
    subst p
    exact ⟨rfl,fun _ _ => ⟨by simp [Legal],rfl⟩⟩
  | cons j js ih =>
    obtain ⟨a,b,left,right,rfl⟩ := used
    obtain ⟨p,legal,rfl⟩ := alternatives_iff.mp left
    obtain ⟨order,tail⟩ := ih right
    refine ⟨by simp [Point.join,lone,order],?_⟩
    intro sel compat
    obtain ⟨front,rest⟩ := compatible.mp compat
    have eq := front j p List.mem_cons_self
    obtain ⟨ready,cost⟩ := tail sel rest
    refine ⟨List.forall_mem_cons.mpr ⟨by rw [eq];exact legal,ready⟩,?_⟩
    rw [variableCost,cost,eq];rfl

end RCompress.Shared.Search.Trade
