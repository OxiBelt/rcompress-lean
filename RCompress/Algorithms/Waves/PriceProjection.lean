import RCompress.Algorithms.Waves.DirectObjective

namespace RCompress.LZ.Wave.Joint.Project

variable {α : Type} (price : α → Price)

def order : Preference α where
  le x y := Under (price x) (price y)
  dec := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := Under.trans

def prune (xs : List α) := (order price).prune xs

def Minimal (possible : Price → Prop) (p : Price) :=
  possible p ∧ ∀ q, possible q → Under q p → q = p

variable {xs : List α} {possible : Price → Prop} {p : Price}

theorem covers (all : ∀ q, possible q → ∃ x ∈ xs, Under (price x) q) (ok : possible p) :
    ∃ x ∈ prune price xs, Under (price x) p := by
  obtain ⟨x,hit,low⟩ := all _ ok
  obtain ⟨y,seen,le⟩ := ((order price).basic xs).covers x hit
  exact ⟨y,seen,Under.trans le low⟩

theorem exact (valid : ∀ x ∈ xs, possible (price x))
    (all : ∀ q, possible q → ∃ x ∈ xs, Under (price x) q) :
    p ∈ (prune price xs).map price ↔ Minimal possible p := by
  have keep := (order price).basic xs
  constructor
  · intro h
    obtain ⟨x,inSet,rfl⟩ := List.mem_map.mp h
    refine ⟨valid _ (keep.valid x inSet),?_⟩
    intro q real le
    obtain ⟨y,mem,low⟩ := covers price all real
    have eq := (order price).unique keep.separate mem inSet (low.trans le)
    subst y;exact le.eq low
  · rintro ⟨ok,best⟩
    obtain ⟨y,mem,low⟩ := covers price all ok
    exact List.mem_map.mpr ⟨y,mem,best _ (valid _ (keep.valid y mem)) low⟩

end RCompress.LZ.Wave.Joint.Project
