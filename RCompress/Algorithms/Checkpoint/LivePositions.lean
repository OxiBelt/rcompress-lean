import RCompress.Algorithms.Checkpoint.ShortestBase
import RCompress.Algorithms.Credit.SpanIndex

namespace RCompress.LZ.Checkpoint
open Credit

def live (n r : Nat) (ts : List Token) := min n (residual r ts)
def unionList (k : Nat) (js : List Nat) := List.range k ++ js.filter (k ≤ ·)
def addresses (n r : Nat) (ts : List Token) := unionList (live n r ts) (indices ts)

variable {j n r : Nat} {ts : List Token}

theorem member :
    j ∈ addresses n r ts ↔ j < live n r ts ∨ Touches ts j := by
  simp only [addresses,unionList,List.mem_append,List.mem_range,List.mem_filter,
    membership,decide_eq_true_eq]
  by_cases low : j < live n r ts
  · simp [low]
  · simp [low,Nat.le_of_not_gt low]

theorem distinct (n r : Nat) (ts : List Token) : (addresses n r ts).Nodup := by
  rw [addresses,unionList,List.nodup_append]
  refine ⟨List.nodup_range,(unique ts).sublist List.filter_sublist,?_⟩
  intro i low j high
  have := List.mem_range.mp low
  have := of_decide_eq_true (List.mem_filter.mp high).2
  omega

theorem limit (hit : j ∈ addresses n r ts) : j < span n r ts := by
  rcases member.mp hit with low|used
  · exact Nat.lt_of_lt_of_le low (Nat.le_max_right ..)
  · exact Nat.lt_of_lt_of_le (below used) (Nat.le_max_left ..)

theorem extent (n r : Nat) (ts : List Token) : (addresses n r ts).length ≤ span n r ts := by
  have sub : addresses n r ts ⊆ List.range (span n r ts) :=
    fun _ mem => List.mem_range.mpr (limit mem)
  simpa using (distinct n r ts).length_le_of_subset sub

theorem dense (wide : (Credit.bill ts).seed ≤ live n r ts) :
    addresses n r ts = List.range (live n r ts) := by
  have e : (indices ts).filter (live n r ts ≤ ·) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j mem
    obtain ⟨a,b⟩ := List.mem_filter.mp mem
    have := below (membership.mp a)
    have := of_decide_eq_true b
    omega
  rw [addresses,unionList,e,List.append_nil]

end RCompress.LZ.Checkpoint
