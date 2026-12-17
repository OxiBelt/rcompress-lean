import RCompress.Formats.Shared.Masks.ActiveBindings

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

namespace Library

def arity (l : Library) := l.transforms.size+1
def index (l : Library) (b : Binding) := min b.ops.toNat l.transforms.size
def group (l : Library) (i : Nat) := (l.transforms[i]?).getD l.builtin.transforms

theorem fits (l : Library) (b : Binding) : l.index b < l.arity := by unfold index arity;omega

theorem ops (l : Library) (b : Binding) : l.group (l.index b) = (l.dict b).transforms := by
  by_cases h : b.ops.toNat < l.transforms.size
  · simp [group,index,Nat.min_eq_left (Nat.le_of_lt h),dict,resolve]
  · have big : l.transforms.size ≤ b.ops.toNat := by omega
    simp [group,index,Nat.min_eq_right big,dict,resolve,Array.getElem?_eq_none big]

theorem bounded (s : Standard) {t : Tables} (ok : t.Valid) : (library s t).arity ≤ 65 := by
  have h := ok.2.1.1
  simp [arity,library];omega

end Library

def touched (l : Library) (bs : List Binding) :=
  bs.map fun b => Need.mk (l.index b) 1

theorem named (l : Library) (bs : List Binding) (i : Nat) :
    0 < demand (touched l bs) i ↔ ∃ b ∈ bs, l.index b = i := by
  constructor
  · intro used
    obtain ⟨x,h,key,_⟩ := reached used
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨b,mem,key⟩
  · rintro ⟨b,mem,rfl⟩
    exact includes (xs := touched l bs) (x := ⟨l.index b,1⟩) (List.mem_map.mpr ⟨b,mem,rfl⟩)

@[noinline] def flags (l : Library) (bs : List Binding) : Array Bool :=
  let used := capacities l.arity (touched l bs)
  (Array.range l.arity).map fun i =>
    if 0 < used[i]?.getD 0 then (l.group i).any fullWord else false

theorem flag (l : Library) {bs : List Binding} {b : Binding} (mem : b ∈ bs) :
    (flags l bs)[l.index b]? = some (eligible (l.dict b)) := by
  have used := (named l bs _).mpr ⟨b,mem,rfl⟩
  simp [flags,l.fits b,cap _ (l.fits b),used,l.ops,eligible]

def indexed (policy : Policy) : Plan := fun l bs =>
  let a := flags l bs
  requests l (fun i b => if a[l.index b]?.getD false then policy i b else 0) bs

theorem indexedEq (policy : Policy) : indexed policy = filtered policy := by
  funext l bs
  dsimp only [indexed,filtered,requests]
  apply List.map_congr_left
  rintro ⟨b,i⟩ h
  have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp h)
  simp [flag l mem,restrict]

end RCompress.Shared.Masks
