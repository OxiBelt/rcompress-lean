import RCompress.Prefix.Train

namespace RCompress.PrefixCode.PM

variable {ns weights : List Nat} {n b : Nat}

/-- Equality in the column bound forces a suffix of selected
    denominations. The first selection excludes all later holes. -/
theorem suffix_column
    (tight : mass (column ns) + 2^(ns.length-occupied ns) = 2^ns.length) :
    ns.Pairwise (fun x y => 0 < x → 0 < y) := by
  induction ns with
  | nil => simp
  | cons v ns ih =>
    have lim : occupied ns ≤ ns.length := List.length_filter_le ..
    have pos := Nat.two_pow_pos (ns.length-occupied ns)
    have bound := high_mass ns
    rw [List.length_cons,Nat.pow_succ] at tight
    cases v with
    | zero =>
      rw [show occupied (0::ns) = occupied ns by simp [occupied],
        show ns.length+1-occupied ns = ns.length-occupied ns+1 by omega,
        Nat.pow_succ] at tight
      change 0 + 2*mass (column ns)+_ = _ at tight
      exact List.pairwise_cons.mpr ⟨fun _ _ h => False.elim (Nat.lt_irrefl _ h),ih (by omega)⟩
    | succ v =>
      rw [show occupied ((v+1)::ns) = occupied ns+1 by simp [occupied],
        Nat.add_sub_add_right] at tight
      change 1 + 2*mass (column ns)+_ = _ at tight
      have full : occupied ns = ns.length := by
        by_cases less : occupied ns < ns.length
        · have := Nat.pow_le_pow_right (by decide : 0 < 2)
            (show 1 ≤ ns.length-occupied ns by omega)
          omega
        · omega
      have all := List.length_filter_eq_length_iff.mp full
      exact List.pairwise_cons.mpr
        ⟨fun y h _ => of_decide_eq_true (all y h),ih (by omega)⟩

theorem nested (room : ∀ k ∈ ns, k ≤ n)
    (tight : mass ns + area ns.length (widths n ns) = n*2^ns.length) :
    Sorted ns := by
  induction n generalizing ns with
  | zero =>
    exact List.pairwise_iff_getElem.mpr (fun _ _ h _ _ =>
      Nat.le_trans (room _ (List.getElem_mem h)) (Nat.zero_le _))
  | succ n ih =>
    have tail : ∀ i ∈ dec ns, i ≤ n := by
      intro i mem
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
      have := room j h
      omega
    have lower := accounting n _ tail
    rw [dec_size] at lower
    have col := high_mass ns
    rw [widths,area_cons,Nat.succ_mul] at tight
    have := peel ns
    have high := suffix_column (ns := ns) (by omega)
    have ordered := ih tail (by rw [dec_size];omega)
    rw [Sorted,dec,List.pairwise_map] at ordered
    exact (high.and ordered).imp (fun h => by omega)

theorem selected_sorted (sorted : Sorted weights) (depth : 0 < b)
    (many : 2 ≤ weights.length) (room : weights.length ≤ 2^b) :
    Sorted (selection (adjusted b weights) b) := by
  let xs := adjusted b weights
  have size : xs.length = weights.length := adjusted_size ..
  have cap : xs.length ≤ 2^b := by omega
  have prices : Sorted xs := adjusted_sorted sorted b
  obtain ⟨⟨len,fit,_⟩,total⟩ := feasible prices depth cap
  have space := full prices depth (by omega) cap (adjusted_positive b weights)
  unfold encode at space
  apply nested fit
  rw [len,space,total,Nat.sub_mul,Nat.one_mul]
  have one : 2^b ≤ xs.length*2^b := Nat.le_mul_of_pos_left _ (by omega)
  omega

end RCompress.PrefixCode.PM
