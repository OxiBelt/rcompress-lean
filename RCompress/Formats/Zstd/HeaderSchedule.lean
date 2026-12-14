import RCompress.Formats.Zstd.MenuRows

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

/-- All emitter-conforming headers, including non-minimal field widths. -/
inductive Admits : List Task → List RawHeader → Prop where
  | nil : Admits [] []
  | cons {t : Task} {ts r rs} : Allowed t.request t.allow r →
    r.desc.unused = false → Admits ts rs → Admits (t::ts) (r::rs)

def Real (ts : List Task) (c : Bill) :=
  ∃ rs, Admits ts rs ∧ bill fee rs = c

def Optimal (ts : List Task) (c : Bill) :=
  Real ts c ∧ ∀ d, Real ts d → SeriesCost.Covers d c → d = c

variable {ts : List Task} {rs : List RawHeader} {c : Bill}

theorem sound (ok : Uses (ts.map Task.options) rs) : Admits ts rs := by
  induction ts generalizing rs with
  | nil => cases ok; exact .nil
  | cons t ts ih =>
    cases ok with
    | cons pick tail =>
      obtain ⟨allowed,bit⟩ := Retarget.selected pick
      exact .cons allowed bit (ih tail)

theorem replacement (ok : Admits ts rs) :
    ∃ xs, Uses (ts.map Task.options) xs ∧ SeriesCost.Covers (bill fee xs) (bill fee rs) := by
  induction ok with
  | nil => exact ⟨[],.nil,Nat.le_refl _,Nat.le_refl _⟩
  | @cons t ts r rs allowed _ _ ih =>
    obtain ⟨s,hit,le⟩ := cover allowed
    obtain ⟨tail,valid,small⟩ := ih
    refine ⟨s::tail,.cons hit valid,?_⟩
    simp only [Cost.NoWorse,cost] at le
    simp only [SeriesCost.Covers,bill,plus,fee] at small ⊢
    omega

theorem sub (ok : SeriesCost.Feasible fee (ts.map Task.options) c) : Real ts c := by
  obtain ⟨xs,valid,eq⟩ := ok
  exact ⟨_,sound valid,eq⟩

theorem complete (ok : Real ts c) : ∃ d,
    SeriesCost.Feasible fee (ts.map Task.options) d ∧ SeriesCost.Covers d c := by
  obtain ⟨rs,valid,rfl⟩ := ok
  obtain ⟨xs,used,le⟩ := replacement valid
  exact ⟨_,⟨_,used,rfl⟩,le⟩

theorem frontier : c ∈ synchronize ts ↔ Optimal ts c := by
  rw [exact]
  constructor
  · rintro ⟨mem,yes⟩
    refine ⟨sub mem,?_⟩
    intro d alt le
    obtain ⟨e,found,small⟩ := complete alt
    have eq := yes _ found ⟨Nat.le_trans small.1 le.1,Nat.le_trans small.2 le.2⟩
    subst e
    exact le.better.antisymm small.better
  · rintro ⟨mem,yes⟩
    obtain ⟨d,found,le⟩ := complete mem
    have eq := yes _ (sub found) le
    exact ⟨eq ▸ found,fun e alt => yes _ (sub alt)⟩

end RCompress.Zstd.Retarget.Archive
