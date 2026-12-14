import RCompress.Formats.Container.LastFooter
import RCompress.Formats.Container.JumpChunk

namespace RCompress.Container.Access

def listed (cs : List Located) := (cs.filterMap Located.directory).head?.map Prod.snd

def seek (a : Array UInt8) (ptr : Nat) : Option (Option Directory) := do
  if ptr = 0 then return none
  let c ← readAt a ptr
  let .directory d := c.value | none
  return some d

theorem floor {cs : List Chunk} {e : Located} {i : Nat} (mem : e ∈ locate i cs) :
    i ≤ e.offset := by
  induction cs generalizing i with
  | nil => contradiction
  | cons c cs ih =>
    rw [locate,List.mem_cons] at mem
    rcases mem with rfl|tail
    · exact Nat.le_refl _
    · have := ih tail;omega

variable {a : Array UInt8} {fr : Frame} {ptr : Nat}

theorem directory (wire : fr.WireWord a.toList) (ok : DirectoryAt fr.entries ptr) :
    seek a ptr = some (listed fr.entries) := by
  cases ok with
  | none empty _ => simp [seek,listed,empty]
  | one presence =>
    obtain ⟨e,mem,hit⟩ := List.mem_filterMap.mp
      (show (ptr,expected fr.entries) ∈ fr.entries.filterMap Located.directory by simp [presence])
    obtain ⟨_,_,_,word,file,pos⟩ := wire.spans mem
    have sec := read word file pos
    have lower : 5 ≤ e.offset := by
      rw [Frame.entries,offsets_eq] at mem;exact floor mem
    rw [Located.directory] at hit
    split at hit
    next d kind =>
      obtain ⟨off,eq⟩ := Prod.mk.inj (Option.some.inj hit)
      rw [off] at sec lower
      simp [listed,presence,seek,show ptr ≠ 0 by omega,sec,kind,eq]
    next => contradiction

theorem contents (ok : DirectoryAt fr.entries ptr) (positive : ptr ≠ 0) :
    listed fr.entries = some (expected fr.entries) := by
  cases ok with
  | none => contradiction
  | one eq => simp [listed,eq]

end RCompress.Container.Access
