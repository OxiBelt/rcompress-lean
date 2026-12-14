import RCompress.Core.PeakJump
import RCompress.Formats.Zstd.HeaderMenu

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

def rounded (w : Nat) := windowSize (Grid.ceiling w)
def fee (r : RawHeader) : Bill := ⟨r.bytes.length,r.meaning.window⟩

variable {q : Request} {allow : Forms} {r a b : RawHeader}

theorem forms (hit : r ∈ menu q allow) :
    ∃ f, (f = multi allow ∨ f = .segment) ∧ allow f = true ∧
      Feasible q f ∧ r = encode q f := by
  obtain ⟨f,inList,got⟩ := List.mem_filterMap.mp hit
  rw [option] at got
  split at got
  next ok =>
    cases got
    exact ⟨f,by simpa using inList,ok.1,ok.2,rfl⟩
  next => contradiction

theorem cheaper (q : Request) :
    (encode q .unknown).bytes.length ≤ (encode q .segment).bytes.length := by
  rw [total,total]
  have lo : 1 ≤ (encode q .segment).desc.sizeBytes := by
    simp only [encode,Descriptor.sizeBytes,Form.single]
    split <;> decide
  have len : (encode q .unknown).desc.sizeBytes = 0 := by
    simp [encode,Descriptor.sizeBytes,sizeTag,Form.single]
  rw [len]
  change 5+1+idWidth (idTag q.dict)+0 ≤ 5+0+idWidth (idTag q.dict)+_
  omega

theorem grid_step {n w : Nat} (le : n ≤ w) (larger : w < rounded n) :
    rounded n = rounded w := by
  have small := Grid.grows le
  have other := Grid.adjoint.mpr (Nat.le_of_lt larger)
  unfold rounded
  rw [Nat.le_antisymm small other]

/-- When a cheaper, larger option crosses w it can only be the
    implicit-size grid header, and its declaration is the next
    grid point. This covers mixed per-frame allow lists too. -/
theorem jump (choice : allow .unknown = true ∨ allow .segment = false)
    (first : a ∈ menu q allow) (second : b ∈ menu q allow) (w : Nat)
    (le : (fee a).peak ≤ w) (above : w < (fee b).peak)
    (saving : (fee b).bytes < (fee a).bytes) : (fee b).peak = rounded w := by
  obtain ⟨f,left,on,l,rfl⟩ := forms first
  obtain ⟨h,right,yes,r,rfl⟩ := forms second
  have neq : f ≠ h := by intro e; subst h; omega
  have enabled : allow .unknown = true := by
    rcases choice with u | s
    · exact u
    · rcases left with rfl|rfl <;> rcases right with rfl|rfl <;> grind
  rw [show multi allow = .unknown by simp [multi,enabled]] at left right
  rcases left with rfl|rfl <;> rcases right with rfl|rfl
  · contradiction
  · have := cheaper q
    simp only [fee] at saving
    omega
  · simp only [fee,encode_window l.2.1,encode_window r.2.1] at le above ⊢
    exact grid_step (Nat.le_trans l.2.2.2.1 le) above
  · contradiction

end RCompress.Zstd.Retarget.Archive
