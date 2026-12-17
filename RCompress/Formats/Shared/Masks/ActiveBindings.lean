import RCompress.Formats.Shared.Masks.ReuseIdentity
import RCompress.Formats.Shared.Masks.CoverLowerBound
import RCompress.Formats.Shared.Masks.FrameDecoder

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

def fullWord (t : Transform) : Bool :=
  match t.op with
  | .all _ => true
  | _ => false

def eligible (d : Dictionary) := d.transforms.any fullWord

def restrict (l : Library) (policy : Policy) : Policy := fun i b =>
  if eligible (l.dict b) then policy i b else 0

def filtered (policy : Policy) : Plan := fun l => requests l (restrict l policy)

theorem use_iff (d : Dictionary) :
    eligible d ↔ ∃ t ∈ d.transforms, ∃ op, t.op = .all op := by
  have law (t : Transform) : fullWord t ↔ ∃ op, t.op = .all op := by
    unfold fullWord
    cases t.op <;> simp
  simp only [eligible,Array.any_eq_true,law]
  constructor
  · rintro ⟨i,h,a⟩
    exact ⟨_,Array.getElem_mem h,a⟩
  · rintro ⟨t,h,a⟩
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp h
    exact ⟨i,hi,a⟩

theorem bypassed {d : Dictionary} (no : eligible d = false)
    {i : Nat} {t : Transform} (found : d.transforms[i]? = some t)
    (m : Tile.Layout) (n j : Nat) (a b : Array UInt64) :
    Cached.run m d.words n a j t = Cached.run m d.words n b j t := by
  unfold Cached.run
  split
  next op eq =>
    have := (use_iff d).mpr ⟨t,Array.mem_of_getElem? found,op,eq⟩
    simp [no] at this
  all_goals rfl

theorem activeEnough (l : Library) (policy : Policy) {bs : List Binding} {b : Binding} {i : Nat}
    (hit : bs[i]? = some b) (active : eligible (l.dict b)) :
    policy i b ≤ demand (filtered policy l bs) (l.key b) := by
  have h := enough l (restrict l policy) hit
  rwa [restrict,ite_eq_left active] at h

theorem reduced (l : Library) (policy : Policy) (bs : List Binding) (i : Nat) :
    demand (filtered policy l bs) i ≤ demand (cover policy l bs) i := by
  apply (threshold ..).mpr
  intro x h eq
  obtain ⟨⟨b,j⟩,mem,rfl⟩ := List.mem_map.mp h
  have low := enough l policy (List.mem_zipIdx_iff_getElem?.mp mem)
  change l.key b = i at eq
  subst i
  change restrict l policy j b ≤ demand (requests l policy bs) (l.key b)
  unfold restrict
  split
  · exact low
  · exact Nat.zero_le _

theorem improvement (m : Tile.Layout) (l : Library) (policy : Policy) (bs : List Binding) :
    slots (allocate m l (filtered policy l bs)) ≤ slots (allocate m l (cover policy l bs)) := by
  rw [physical,physical]
  exact sumBound _ fun i _ => grow _ _ (reduced l policy bs i)

end RCompress.Shared.Masks
