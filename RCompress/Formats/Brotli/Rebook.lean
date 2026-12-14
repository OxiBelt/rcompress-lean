import RCompress.Spec.WidthPad
import RCompress.Algorithms.FlatTable
import RCompress.Formats.Brotli.BoundBooks

namespace RCompress.Brotli.Bridge
open Wire PrefixCode Run Run.Aux

variable {n m depth : Nat} {ws ids : List Nat} {skew : Bool} {c : Code}

theorem fits_pad : Fits (paddedTo m ws) depth ↔ Fits ws depth := by
  rw [Fits,Fits,used_pad]
  refine and_congr_right fun _ => ⟨fun h w hit => h w (List.mem_append_left _ hit),?_⟩
  intro h w hit
  rcases List.mem_append.mp hit with front | back
  · exact h w front
  · rw [(List.mem_replicate.mp back).2]; exact Nat.zero_le _

/-- Zero suffixes change neither the Kraft test nor the exact compiled
    alphabet. Extensional equality here includes the parsing function. -/
theorem complete_pad (ws : List Nat) (m depth : Nat) :
    complete depth (paddedTo m ws) = complete depth ws := by
  by_cases ok : Fits ws depth
  · have also : Fits (paddedTo m ws) depth := fits_pad.mpr ok
    rw [complete,dite_eq_left also,complete,dite_eq_left ok,used_pad]
    split
    · congr 2
      apply Collapse.sameAlphabet
      · intro i
        change 0 < width _ i ↔ 0 < width _ i
        rw [width_pad]
      · exact word_pad ws m
    · rfl
  · rw [complete,dite_eq_right (mt fits_pad.mp ok),complete,dite_eq_right ok]

theorem enlarge (size : n ≤ m) (few : 2 ≤ ids.length ∧ ids.length ≤ 4)
    (inside : ∀ i ∈ ids, i < n) (skew : Bool) :
    assignSimple m ids skew = paddedTo m (assignSimple n ids skew) := by
  have range (i : Nat) (hit : i ∈ ids) := Nat.lt_of_lt_of_le (inside i hit) size
  apply List.ext_getElem
  · simp [paddedTo,assignSimple,Nat.add_sub_of_le size]
  intro i l r
  have left : i < m := by simpa [assignSimple] using l
  have eq : width (assignSimple m ids skew) i = width (assignSimple n ids skew) i := by
    by_cases fits : i < n
    · rw [width,width,assignSimple,assignSimple,List.getElem?_map,List.getElem?_map,
        List.getElem?_range left,List.getElem?_range fits]
    · have out : i ∉ ids := fun h => fits (inside i h)
      have a := mt (Tiny.assigned few.1 few.2 inside skew i).mp out
      have b := mt (Tiny.assigned few.1 few.2 range skew i).mp out
      omega
  have padded := eq.trans (width_pad _ m i).symm
  simpa only [width,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,Option.getD_some]
    using padded

theorem simple_equal (few : 1 ≤ ids.length ∧ ids.length ≤ 4)
    (left : ids.all (· < n)) (right : ids.all (· < m)) (skew : Bool) :
    simpleBook n ids skew = simpleBook m ids skew := by
  unfold simpleBook
  simp only [left,right,and_true]
  split
  · split
    · rfl
    next many =>
      have two : 2 ≤ ids.length := by
        by_cases low : ids.length = 1
        · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp low
          exact False.elim (many i rfl)
        · omega
      have bound {k : Nat} (ok : ids.all (· < k)) i h :=
        of_decide_eq_true (List.all_eq_true.mp ok i h)
      rcases Nat.le_total n m with h|h
      · rw [enlarge h ⟨two,few.2⟩ (bound left),complete_pad]
      · rw [enlarge h ⟨two,few.2⟩ (bound right),complete_pad]
  · rfl

theorem simple_transport (few : 1 ≤ ids.length ∧ ids.length ≤ 4)
    (src : simpleBook n ids skew = some c) :
    simpleBook m ids skew = some c ↔ c.Limited m := by
  refine ⟨simple_bound,fun limit => ?_⟩
  have left := (Bounded.limited_ids few src).mp (simple_bound src)
  have right := (Bounded.limited_ids few src).mp limit
  rwa [← simple_equal few left right]

end RCompress.Brotli.Bridge
