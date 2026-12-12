import RCompress.Formats.Brotli.Resume.Normal

namespace RCompress.Brotli.Resume
open Wire

variable {s t : Stage} {a r bits tail : Bits} {pos limit : Nat} {h : History}

/-- Any transition exposed by a prefix has to agree with the first
    transition of a successful completion, even when input is pending. -/
theorem Step.affordable (one : Step pos s t a) (completion : Run pos s h bits)
    (same : a ++ r = bits ++ tail) : t.demand ≤ h.bytes.size := by
  cases completion with
  | stop => cases one
  | @next _ _ u front _ rest first more =>
    rw [List.append_assoc] at same
    have exec := one.read r
    rw [same,first.read] at exec
    have eq := (Prod.mk.inj (Option.some.inj exec)).1
    rw [← eq]
    exact more.bound

namespace Cursor

variable {before after : Cursor} {xs extra out : Bytes}

theorem successful (safe : after.stage.demand ≤ limit)
    (accepted : (after.feed limit extra).finish = some out) :
    ∃ h word tail, Run after.phase after.stage h word ∧
      after.suffix ++ unpack extra = word ++ tail ∧ out = h.bytes.toList ∧ h.bytes.size ≤ limit := by
  obtain ⟨h,tail,e,_,rfl⟩ := end_iff.mp accepted
  have align : (after.phase + (after.suffix ++ unpack extra).length)%8 = 0 := by
    have := after.aligned
    rw [List.length_append,unpack_length]
    omega
  obtain ⟨bound,_,run,eq⟩ := (finished_iff safe align).mp e
  exact ⟨_,_,_,run,eq,rfl,bound⟩

theorem reprice {newLimit : Nat} (delivery : Delivered limit before xs after)
    (accepted : (after.feed limit extra).finish = some out) (fit : out.length ≤ newLimit) :
    before.stage.demand ≤ newLimit ∧ Delivered newLimit before xs after := by
  obtain ⟨⟨front,trace,split⟩,safe,pause⟩ := delivery
  obtain ⟨h,bits,tail,run,eq,rfl,cap⟩ := successful safe accepted
  rw [Array.length_toList] at fit
  have small := Nat.le_trans run.bound fit
  refine ⟨Nat.le_trans trace.demand small,⟨_,trace,split⟩,small,?_⟩
  intro t a r step word _
  rw [word,List.append_assoc] at eq
  exact pause _ _ _ step word (Nat.le_trans (step.affordable run eq) cap)

end Cursor
end RCompress.Brotli.Resume
