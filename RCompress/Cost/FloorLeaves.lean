import RCompress.Cost.FloorCensus
import RCompress.Cost.WidthFloor

namespace RCompress.Deflate.Dynamic.Floor
open Wire PrefixCode

theorem limited {t : Nat} {xs : List Nat}
    (ok : ∀ w ∈ xs, 0 < w → t ≤ w) : used xs 15 ≤ support xs * 2^(15-t) := by
  induction xs with
  | nil =>
    have eq : ∀ b, used [] b = 0 := by intro b;induction b <;> simp [used, *]
    rw [eq];exact Nat.zero_le _
  | cons w xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have le := ih tail
    rw [PM.contribution]
    have next : support (w::xs) = support xs + (if 0 < w then 1 else 0) := by
      simp [support,List.countP_cons]
    rw [next,Nat.add_mul]
    refine Nat.add_le_add le ?_
    split
    next h =>
      rw [ite_eq_left h.1,Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (head h.1) _)
    next => exact Nat.zero_le _

theorem leaves {t : Nat} {xs : List Nat} (lo : 2 ≤ t) (hi : t ≤ 15)
    (ok : ∀ w ∈ xs, 0 < w → t ≤ w) (kind : Accepted .complete xs) :
    support xs = 0 ∨ 2^t ≤ support xs := by
  rcases kind with no|full|small
  · contradiction
  · right
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (15-t))
    rw [← Nat.pow_add,Nat.add_sub_of_le hi,← full]
    exact limited ok
  · left
    apply List.countP_eq_zero.mpr
    intro w mem
    have low := ok w mem
    have high := of_decide_eq_true (List.all_eq_true.mp small.1 w mem)
    rw [decide_eq_true_eq];omega

theorem height {m : Metadata} {xs : List Nat} {bs : Bits}
    (path : Widths m.alphabet none xs bs) :
    ∀ w ∈ xs, 0 < w → 10-m.fields.length/2 ≤ w := by
  intro w mem pos
  obtain ⟨lt,on⟩ := declared path (by simp) w mem pos
  have order : (List.range 16).all (fun i => decide (0 < i →
      20 ≤ 2*i + (permutation.idxOf i+1))) = true := by decide +kernel
  have cmp := of_decide_eq_true
    (List.all_eq_true.mp order w (List.mem_range.mpr lt)) pos
  have live : 0 < width (scatter m.fields) w := on
  rw [width,scatter,List.getElem?_map,List.getElem?_range (by omega),Option.map_some,
    Option.getD_some] at live
  by_cases less : permutation.idxOf w < m.fields.length
  · omega
  · rw [List.getElem?_eq_none (by omega)] at live;contradiction

theorem sizePos {xs : List Nat} {i : Nat} (h : 0 < width xs i) :
    0 < support xs := by
  rw [width] at h
  cases hit : xs[i]? with
  | none => rw [hit] at h;contradiction
  | some k =>
    rw [hit,Option.getD_some] at h
    exact List.countP_pos_iff.mpr ⟨k,List.mem_of_getElem? hit,decide_eq_true h⟩

end RCompress.Deflate.Dynamic.Floor
