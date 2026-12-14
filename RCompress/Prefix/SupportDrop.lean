import RCompress.Prefix.UnusedMass

namespace RCompress.PrefixCode.PM

variable {ws ls xs : List Nat} {i j b k m : Nat}

theorem has_two (lt : i < j) (a : 0 < width ws i) (c : 0 < width ws j) :
    2 ≤ (active ws).length := by
  have low : 1 ≤ (active (ws.take j)).length := by
    apply List.length_pos_iff.mpr
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? (i := i) (by
      rw [List.getElem?_take,ite_eq_left lt];exact (width_spec a).1),decide_eq_true a⟩)
  have high : 1 ≤ (active (ws.drop j)).length := by
    apply List.length_pos_iff.mpr
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? (i := 0) (by
      rw [List.getElem?_drop,Nat.add_zero];exact (width_spec c).1),decide_eq_true c⟩)
  have h := Nat.add_le_add low high
  rwa [← List.length_append,active,active,← List.filter_append,List.take_append_drop] at h

theorem shorten_by (floor : ∀ x ∈ xs, m ≤ x) (same : ls.length = xs.length)
    (mem : k ∈ ls) (range : 0 < k ∧ k ≤ b) (fit : ∀ l ∈ ls, l ≤ b) :
    ∃ ys, ys.length = ls.length ∧ (∀ j ∈ ys, j ≤ b) ∧
      area b ys = area b ls + 2^(b-k) ∧ pathCost xs ys + m ≤ pathCost xs ls := by
  induction xs generalizing ls with
  | nil =>
    have : ls = [] := List.length_eq_zero_iff.mp same
    subst ls;contradiction
  | cons x xs ih =>
    cases ls with
    | nil => contradiction
    | cons a tail =>
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp floor
      obtain ⟨head,valid⟩ := List.forall_mem_cons.mp fit
      rcases List.mem_cons.mp mem with rfl | later
      · refine ⟨(k-1)::tail,rfl,List.forall_mem_cons.mpr ⟨by omega,valid⟩,?_,?_⟩
        · rw [area_cons,area_cons,show b-(k-1) = b-k+1 by omega,Nat.pow_succ]
          omega
        · have eq : x*k = x*(k-1)+x := by
            rw [← Nat.mul_succ,show (k-1).succ = k by omega]
          rw [path_cons,path_cons];omega
      · obtain ⟨ys,len,h,eq,cheap⟩ := ih rest (Nat.succ.inj same) later valid
        exact ⟨a::ys,by simp [len],List.forall_mem_cons.mpr ⟨head,h⟩,
          by rw [area_cons,area_cons,eq,Nat.add_assoc],by rw [path_cons,path_cons];omega⟩

theorem penalty (depth : 0 < b) (room : (active ws).length ≤ 2^b)
    (many : 2 ≤ (active ws).length) (ok : Fits ls b) (cov : Covers ws ls)
    (skip : width ws i = 0) (pos : 0 < width ls i)
    (floor : ∀ x ∈ active ws, m ≤ x) :
    pathCost ws (sparse ws b) + m ≤ pathCost ws ls := by
  obtain ⟨sub,size,live,fee⟩ := projection cov
  have bound := Fits_sublist ok sub
  have slack := Nat.lt_of_lt_of_le (release ok cov skip pos) ok.1
  rw [occupancy (fun d m => ⟨live d m,bound.2 d m⟩)] at slack
  cases top : (compress ws ls).max? with
  | none =>
    rw [List.max?_eq_none_iff.mp top,List.length_nil] at size
    omega
  | some d =>
    obtain ⟨mem,cap⟩ := List.max?_eq_some_iff.mp top
    have divides := Nat.dvd_sub (Nat.pow_dvd_pow 2 (show b-d ≤ b by omega))
      (area_divisible b cap)
    have space := Nat.le_of_dvd (show 0 < 2^b - area b (compress ws ls) by omega) divides
    obtain ⟨ys,len,limit,cost,cheap⟩ := shorten_by floor size mem
      ⟨live _ mem,bound.2 _ mem⟩ bound.2
    have fit : Kraft (active ws).length b ys := ⟨len.trans size,limit,by omega⟩
    have full : Fits ys b :=
      ⟨by rw [occupancy (fun d m => ⟨fit.positive many m,limit d m⟩)]
          exact fit.space,limit⟩
    have le := dense_min depth room fit.size full (fun _ => fit.positive many)
    rw [sparse,(reinsert (weights := ws) (dense_ok depth room).1 b).2.2.2,← fee]
    exact Nat.le_trans (Nat.add_le_add_right le _) cheap

end RCompress.PrefixCode.PM
