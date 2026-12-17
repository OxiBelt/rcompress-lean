import RCompress.Formats.Shared.Masks.ActivationRule
import RCompress.Formats.Shared.Search.AttainSearch

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

namespace Repeated

def file : Shared.File :=
  ⟨[],[],[Search.Length.Saturated.bank],List.replicate 64 ⟨0,0⟩,none⟩

theorem valid : file.Valid false := by
  have base := Search.Length.Saturated.valid
  refine ⟨base.1,base.2.1,base.2.2.1,?_⟩
  simp [file,Bindings.Valid,Bindings.present,Bindings.legal,Binding.Valid,
    -List.reduceReplicate]

def quota : Policy := fun _ _ => 2048
def work := List.replicate 64 (Need.mk 0 2048)
def lib (s : Standard) := library s file.tables

theorem profile (s : Standard) : cover quota (lib s) file.tables.map.pairs = work := by
  have key (b : Binding) : (lib s).key b = 0 := by
    simp [Library.key,lib,library,file]
  simp [cover,quota,requests,key,file,work]

theorem usable (s : Standard) :
    eligible ((lib s).dict ⟨0,0⟩) := by
  apply (use_iff _).mpr
  have h : Search.Length.Saturated.bank.ops[0]? = some ⟨0,0,22⟩ := rfl
  have at0 := Recipes.expand_at _ h
  change ∃ t ∈ Search.Length.Saturated.bank.expand, ∃ op, t.op = .all op
  exact ⟨_,Array.mem_of_getElem? at0,.shift 0,rfl⟩

theorem chosen (s : Standard) (tax : Nat) :
    Inspect.dispatch quota tax (lib s) file.tables.map.pairs = work := by
  rw [Inspect.dispatchEq,← profile s]
  dsimp only [filtered,cover,requests]
  apply List.map_congr_left
  rintro ⟨b,i⟩ h
  have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)
  have eq : b = ⟨0,0⟩ := (List.mem_replicate.mp mem).2
  simp only [eq,restrict,usable s,↓reduceIte]

theorem count (s : Standard) : (lib s).count = 1 := rfl

theorem fullSize (s : Standard) : charge (lib s) 0 2048 = 13504 := by
  change Page.usage ⟨depths,#[]⟩ 2048 28 = 13504
  decide +kernel

theorem amount : demand work 0 = 2048 := by
  apply Nat.le_antisymm
  · rw [threshold]
    intro x h _
    have eq : x = ⟨0,2048⟩ := (List.mem_replicate.mp h).2
    rw [eq];exact Nat.le_refl _
  · exact includes (xs := work) (x := ⟨0,2048⟩) (List.mem_replicate.mpr ⟨by decide,rfl⟩)

theorem single (l : Library) (xs : List Need) (one : l.count = 1) :
    footprint l xs = charge l 0 (demand xs 0) := by
  simp only [footprint,one,extent]
  simp

theorem held (s : Standard) (m : Tile.Layout) :
    slots (allocate m (lib s) work) = 13504 :=
  (physical ..).trans ((single _ work (count s)).trans
    ((congrArg (charge (lib s) 0) amount).trans (fullSize s)))

theorem separate (s : Standard) : standalone (lib s) work = 864256 := by
  rw [standalone,work,List.map_replicate,fullSize]
  decide +kernel

theorem savings (s : Standard) (m : Tile.Layout) :
    let l := lib s
    let xs := cover quota l file.tables.map.pairs
    slots (allocate m l xs) = 13504 ∧ standalone l xs = 864256 ∧ reuse l xs = 850752 := by
  have agg := identity _ _ (requestBound (lib s) quota file.tables.map.pairs)
  rw [← show cover quota (lib s) file.tables.map.pairs =
      requests (lib s) quota file.tables.map.pairs from rfl,profile,separate] at agg
  have used := held s m
  rw [physical] at used
  simp only [profile,held,separate,true_and]
  omega

theorem decode (m : Tile.Layout) (s : Standard) (tax k : Nat) (xs : Bytes) :
    Masks.decompress m (Inspect.dispatch quota tax) s false file.put k xs =
      Shared.inflate s file k xs := by
  rw [decoder,Shared.via_file _ valid]

end Repeated

end RCompress.Shared.Masks
