import RCompress.Spec.WidthPad

namespace RCompress.Brotli.Run.Tiny
open PrefixCode Wire Aux

def support (ws : List Nat) := (List.range ws.length).filter fun i => 0 < width ws i

def orders : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun i => (orders n (xs.erase i)).map (i::·)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

variable {ws ids : List Nat} {n i : Nat} {skew : Bool} {c : Code}

theorem enumerate (same : ids.Perm ws) : ids ∈ orders ws.length ws := by
  rw [← same.length_eq]
  induction ids generalizing ws with
  | nil => exact List.mem_cons_self ..
  | cons i ids ih =>
    have sub := same.erase i
    rw [List.erase_cons_head] at sub
    exact List.mem_flatMap.mpr ⟨i,same.mem_iff.mp (List.mem_cons_self ..),
      List.mem_map.mpr ⟨ids,ih sub,rfl⟩⟩

theorem number (size : ws.length = n) : (orders n ws).length = fact n := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih =>
    rw [orders,List.length_flatMap]
    have same := List.map_congr_left (l := ws)
      (f := fun i => ((orders n (ws.erase i)).map (i::·)).length)
      (g := fun _ => fact n)
      (fun i hit => by rw [List.length_map];exact ih (by rw [List.length_erase_of_mem hit,size];rfl))
    rw [same,List.map_const',List.sum_replicate_nat,size,fact]

theorem support_ok (ws : List Nat) (i : Nat) : i ∈ support ws ↔ 0 < width ws i := by
  simp only [support,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨width_pos h,h⟩⟩

theorem assigned (lo : 2 ≤ ids.length) (hi : ids.length ≤ 4) (bound : ∀ i ∈ ids, i < n)
    (skew : Bool) (i : Nat) : 0 < width (assignSimple n ids skew) i ↔ i ∈ ids := by
  have shape : (simpleLengths ids.length skew).length = ids.length ∧
      ∀ x ∈ simpleLengths ids.length skew, 0 < x := by
    rcases (show ids.length = 2 ∨ ids.length = 3 ∨ ids.length = 4 by omega) with h|h|h <;>
      cases skew <;> simp [simpleLengths,h]
  by_cases fit : i < n
  · rw [width,assignSimple,List.getElem?_map,List.getElem?_range fit]
    change 0 < width (simpleLengths ids.length skew) (ids.idxOf i) ↔ _
    constructor
    · intro pos
      have := width_pos pos
      rw [shape.1] at this
      exact List.idxOf_lt_length_iff.mp this
    · intro mem
      have inBounds : ids.idxOf i < (simpleLengths ids.length skew).length := by
        rw [shape.1];exact List.idxOf_lt_length_iff.mpr mem
      rw [width,List.getElem?_eq_getElem inBounds,Option.getD_some]
      exact shape.2 _ (List.getElem_mem _)
  · have out : (assignSimple n ids skew).length ≤ i := by simp [assignSimple];omega
    rw [width,List.getElem?_eq_none out]
    simp [show i ∉ ids from fun h => fit (bound i h)]

theorem info (ok : Input n ws) (same : Has c ws) (count : 1 ≤ ids.length ∧ ids.length ≤ 4)
    (built : simpleBook n ids skew = some c) :
    ids.Perm (support ws) ∧ 2 ≤ ids.length ∧ assignSimple n ids skew = paddedTo n ws := by
  unfold simpleBook at built
  split at built
  next valid =>
    have range (i : Nat) (h : i ∈ ids) : i < n := of_decide_eq_true (List.all_eq_true.mp valid.2 i h)
    split at built
    next i =>
      cases built
      obtain ⟨active,len⟩ := same i
      have pos := active.mp rfl
      have eq : 0 = width ws i := len rfl
      omega
    next neq =>
      have lo : 2 ≤ ids.length := by
        by_cases low : ids.length = 1
        · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp low
          exact False.elim (neq a rfl)
        · omega
      have eq := widths_eq same built
      refine ⟨?_,lo,?_⟩
      · apply (List.perm_ext_iff_of_nodup valid.1 (List.nodup_range.sublist List.filter_sublist)).mpr
        intro i
        rw [← assigned lo count.2 range skew,eq]
        exact (support_ok ws i).symm
      · have len : (assignSimple n ids skew).length = n := by simp [assignSimple]
        have room : (paddedTo n ws).length = n := by simp [paddedTo,Nat.add_sub_of_le ok.size]
        apply List.ext_getElem (len.trans room.symm)
        intro i l r
        have h := (eq i).trans (width_pad ws n i).symm
        simpa [width,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r] using h
  next => contradiction

end RCompress.Brotli.Run.Tiny
