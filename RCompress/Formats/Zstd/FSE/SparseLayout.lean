import RCompress.Algorithms.SparseDP
import RCompress.Formats.Zstd.Huffman.DyadicCosts

namespace RCompress.Zstd.FSE.Sparse
open PrefixCode Wire

def describe (d : Nat) (ks : List Nat) : Description := ⟨d,distribution d ks⟩

def machine (d : Nat) (ks : List Nat) := build d (distribution d ks)

variable {d i : Nat} {ks : List Nat} {ev : List Demand}

theorem oneMass (ps : Distribution) (few : (ps.filter (· != 0)).length ≤ 1)
    {m : Nat} (small : ∀ x ∈ ps, x.natAbs ≤ m) : (ps.map Int.natAbs).sum ≤ m := by
  induction ps generalizing m with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
    by_cases zero : x = 0
    · subst x;simp at few;simpa using ih few tail
    rw [List.filter_cons,ite_eq_left (bne_iff_ne.mpr zero),List.length_cons] at few
    have absent : ∀ y ∈ xs, y = 0 := by
      intro y hit
      by_cases miss : y = 0
      · exact miss
      have mem : y ∈ xs.filter (· != 0) := List.mem_filter.mpr ⟨hit,bne_iff_ne.mpr miss⟩
      have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem mem)
      omega
    have rest : (xs.map Int.natAbs).sum ≤ 0 :=
      ih (by omega) (fun y hit => by rw [absent y hit];decide)
    rw [List.map_cons,List.sum_cons];omega

theorem multi (ok : Feasible d ev ks) (pos : 0 < d) : multiple (distribution d ks) := by
  have small (x) (mem : x ∈ distribution d ks) : x.natAbs ≤ 2^(d-1) := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    rw [count]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.two_pow_pos _
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d-k ≤ d-1)
  unfold multiple
  apply Classical.byContradiction
  intro bad
  have bound : mass d ks ≤ 2^(d-1) := oneMass _ (by omega) small
  rw [ok.2] at bound
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : d-1 < d)) bound

theorem validDesc (ok : Feasible d ev ks) (size : ev.length ≤ 12)
    (scope : 5 ≤ d ∧ d ≤ 6) : (describe d ks).Valid 6 12 := by
  obtain ⟨n,valid⟩ := describes ok.1
  rw [ok.2] at valid
  exact ⟨scope.1,by change d < 21;omega,scope.2,by
    change (distribution d ks).length ≤ 12
    rw [distribution,List.length_map];omega,multi ok (by omega),valid⟩

theorem supported (valid : Admissible d ev ks) {x : Demand} (hit : ev[i]? = some x)
    (live : x.required = true) :
    ∃ k, ks[i]? = some k ∧ 0 < k ∧ k ≤ d+1 := by
  induction valid generalizing i with
  | empty => simp at hit
  | implicitEnd off _ ih =>
    cases i with
    | zero => cases hit;rw [live] at off;contradiction
    | succ i =>
      obtain ⟨k,h,_⟩ := ih (i := i) hit
      simp at h
  | hole off _ _ ih =>
    cases i with
    | zero => cases hit;rw [live] at off;contradiction
    | succ i => exact ih (i := i) hit
  | live pos le _ ih =>
    cases i with
    | zero => exact ⟨_,rfl,pos,le⟩
    | succ i => exact ih (i := i) hit

structure Priced (d : Nat) (ks : List Nat) (i : Nat) : Prop where
  positive : 0 < width (widths d ks) i
  limit : width (widths d ks) i ≤ d
  exact : massAt (distribution d ks) i = 2^(d-width (widths d ks) i)
  layout : (machine d ks).Layout i
  length : ((machine d ks).source i).length = 2^(d-width (widths d ks) i)

theorem prices (ok : Feasible d ev ks) (pos : 4 ≤ d)
    {x : Demand} (hit : ev[i]? = some x) (live : x.required = true) : Priced d ks i := by
  obtain ⟨k,get,lo,hi⟩ := supported ok.1 hit live
  have widthK : width (widths d ks) i = min d k := by simp [width,widths,get]
  have n := (tagged lo hi).2.2
  have exact : massAt (distribution d ks) i = 2^(d-width (widths d ks) i) := by
    rw [widthK,massAt,distribution,List.getElem?_map,get];exact n
  have full := (describes ok.1).2
  rw [ok.2] at full
  have upper : massAt (distribution d ks) i < 2^d := by
    rw [← ok.2];exact strict_mass (multi ok (by omega)) i
  have first : 0 < massAt (distribution d ks) i := by rw [exact];exact Nat.two_pow_pos _
  have len : (symbols d (distribution d ks)).toList.length = 2^d := by simp [symbols,scatter_size]
  refine ⟨by omega,by omega,exact,built_layout pos full first upper,?_⟩
  rw [machine,built_source pos full,
    (positions_spec _ _ _ (Nat.le_of_eq len.symm)).1,List.take_of_length_le (Nat.le_of_eq len),
    symbols_count pos full,exact]

end RCompress.Zstd.FSE.Sparse
