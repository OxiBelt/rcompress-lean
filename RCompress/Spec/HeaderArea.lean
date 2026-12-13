import RCompress.Spec.HeaderColumns
import RCompress.Prefix.Complete

namespace RCompress.Deflate.Describe.Joint
open RCompress.Deflate.Dynamic PrefixCode

def slot (d : Nat) := if d = 0 then 0 else 2^(7-d)
def area (ds : List Nat) := (ds.map slot).sum
def Small (ds : List Nat) := ∀ d ∈ ds, d < 8

structure Shape (ds : List Nat) : Prop where
  low : 4 ≤ ds.length
  high : ds.length ≤ 19
  bound : Small ds
  complete : area ds = 128

variable {ds : List Nat} {m : Metadata} {b : Books} {d : Nat}

theorem nonempty (pos : 0 < d) : 0 < slot d := by
  rw [slot,ite_eq_right (Nat.ne_of_gt pos)]
  exact Nat.two_pow_pos _

@[simp] theorem area_cons (d : Nat) (ds : List Nat) : area (d::ds) = slot d + area ds := rfl
@[simp] theorem area_nil : area [] = 0 := rfl

def positions := (List.range 19).map (fun i => permutation.idxOf i)

theorem arranged : positions.Perm (List.range 19) := by
  have checked : (List.range 19).all (fun i => positions.count i == (List.range 19).count i) =
      true := by decide +kernel
  have range : positions.all (· < 19) = true := by decide +kernel
  apply List.perm_iff_count.mpr
  intro i
  by_cases live : i < 19
  · exact beq_iff_eq.mp (List.all_eq_true.mp checked _ (List.mem_range.mpr live))
  have a : i ∉ positions := fun hit => live (of_decide_eq_true (List.all_eq_true.mp range _ hit))
  have c : i ∉ List.range 19 := fun hit => live (List.mem_range.mp hit)
  rw [List.count_eq_zero_of_not_mem a,List.count_eq_zero_of_not_mem c]

theorem padded (fit : ds.length ≤ 19) :
    (List.range 19).map (width ds) = ds ++ List.replicate (19-ds.length) 0 := by
  apply List.ext_getElem
  · simp [Nat.add_sub_of_le fit]
  intro i h z
  rw [List.getElem_map,List.getElem_range,width]
  by_cases inside : i < ds.length
  · rw [List.getElem_append_left inside,List.getElem?_eq_getElem inside];rfl
  next =>
    have past : ds.length ≤ i := by omega
    rw [List.getElem_append_right past,List.getElem_replicate,List.getElem?_eq_none past];rfl

theorem rearrange (fit : ds.length ≤ 19) :
    (scatter ds).Perm (ds ++ List.replicate (19-ds.length) 0) := by
  rw [← padded fit]
  simpa only [positions,scatter,List.map_map,Function.comp_def,width] using arranged.map (width ds)

theorem occupancy (ok : Small ds) : used ds 7 = area ds := by
  induction ds with
  | nil => decide +kernel
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [PM.contribution,ih tail,area_cons,slot]
    by_cases absent : d = 0
    · simp [absent]
    · rw [ite_eq_right absent,ite_eq_left (by omega),Nat.add_comm]

theorem capacity (fit : ds.length ≤ 19) (ok : Small ds) :
    used (scatter ds) 7 = area ds ∧ Small (scatter ds) := by
  have perm := rearrange fit
  have all : Small (scatter ds) := by
    intro x mem
    rcases List.mem_append.mp (perm.mem_iff.mp mem) with given | extra
    · exact ok x given
    · rw [List.eq_of_mem_replicate extra];decide
  refine ⟨?_,all⟩
  rw [occupancy all,area,(perm.map slot).sum_nat,List.map_append,List.sum_append]
  simp [area,slot,List.map_replicate]

theorem from_meta (valid : m.valid .complete) : Shape m.fields := by
  obtain ⟨_,_,_,_,lo,hi,small,full⟩ := valid
  have closed := full.resolve_left (by decide)
  exact ⟨lo,hi,small,(capacity hi small).1.symm.trans closed⟩

theorem to_meta (counts : CountsOK b) (ok : Shape ds) :
    ∃ m, Dynamic.plan b ds = some m ∧ m.valid .complete ∧ m.fields = ds := by
  obtain ⟨price,limit⟩ := capacity ok.high ok.bound
  have filled := price.trans ok.complete
  have safe : Fits (scatter ds) 7 := ⟨Nat.le_of_eq filled,fun i mem => Nat.le_of_lt_succ (limit i mem)⟩
  unfold Dynamic.plan
  rw [dite_eq_left safe]
  exact ⟨_,rfl,⟨counts.1,counts.2.1,counts.2.2.1,counts.2.2.2,ok.low,ok.high,ok.bound,
    .inr filled⟩,rfl⟩

end RCompress.Deflate.Describe.Joint
