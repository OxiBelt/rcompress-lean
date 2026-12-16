import RCompress.Formats.Zstd.Reverse.AnchorFrequency
import RCompress.Formats.Zstd.Reverse.RepeatShift

namespace RCompress.Zstd.Backward.Anchor
open LZ RCompress.Zstd.Seq

def apart (prior : Option Nat) : List Token → Bool
  | [] => true
  | .lit _ :: ts => apart none ts
  | .copy d _ :: ts => decide (prior ≠ some d) && apart (some d) ts

def normal (ts : List Token) := apart none ts

variable {r : Repeats} {ts : List Token} {h v : Bytes} {l : Nat}

theorem adjacent (diff : r.first ≠ r.second) (ts : List Token) (l : Nat) :
    clean r (asks l ts) = apart (if l = 0 then some r.first else none) ts := by
  induction ts generalizing r l with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | lit b => simpa only [asks,apart,Nat.succ_ne_zero,ite_false] using ih diff (l+1)
    | copy d k =>
      rw [asks,clean,apart,ih (diverse diff _),first]
      by_cases z : l = 0 <;> simp [Clear,diff,z,ne_comm]

theorem start (diff : r.first ≠ r.second) (ok : Expands Group.limits [] ts v) :
    clean r (asks 0 ts) = normal ts := by
  rw [adjacent diff]
  cases ts with
  | nil => rfl
  | cons t ts =>
    cases t with
    | lit => rfl
    | copy d n =>
      obtain ⟨_,_,head,_,_⟩ := expands_cons.mp ok
      have pos := head.2.2.1
      have room := head.2.2.2.1
      simp only [List.length_nil] at room
      omega

theorem legal (ok : Expands Group.limits h ts v) (l : Nat) : Valid (asks l ts) := by
  induction ok generalizing l with
  | nil => simp [Valid,asks]
  | @cons h t ts a b head _ ih =>
    cases t with
    | lit => exact ih _
    | copy d k => exact List.forall_mem_cons.mpr ⟨head.2.2.1,ih 0⟩

theorem iff_attained (diff : r.first ≠ r.second) (ok : Expands Group.limits [] ts v) :
    normal ts ↔ ∃ vs t, Realizes r (asks 0 ts) vs t ∧
      offsetPrice vs = offsetPrice (predict r (asks 0 ts)) := by
  rw [← start diff ok]
  exact Anchor.exact r (legal ok _)

theorem assign (diff : r.first ≠ r.second) (ok : Expands Group.limits [] ts v)
    (neat : normal ts) :
    Realizes r (asks 0 ts) (predict r (asks 0 ts)) (anchor r (asks 0 ts)) :=
  success (legal ok _) (by rw [start diff ok];exact neat)

end RCompress.Zstd.Backward.Anchor
