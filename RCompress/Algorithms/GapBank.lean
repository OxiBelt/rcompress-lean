import RCompress.Spec.GapModel
import RCompress.Algorithms.DepthSelect

namespace RCompress.Brotli.Write.Train.Extension
open PrefixCode PrefixCode.PM.Gaps

def family (hist : List Nat) (t : Nat) :=
  let required := mask t hist
  (depths required).map (PM.forced required hist)

def steps (hist : List Nat) (budget : Nat) := 0 :: (thresholds hist).take budget

def rows (hist : List Nat) (budget : Nat) :=
  (distinctRows ((steps hist budget).reverse.flatMap (family hist))).reverse

variable {xs hist ws : List Nat} {n d t budget : Nat}

theorem two (source : Source n xs) (many : Uniform xs ≠ true) :
    2 ≤ (PM.active (histogram n xs)).length := by
  have locations : (List.range n).map (width (histogram n xs)) = histogram n xs := by
    have eq := Run.Aux.padded (Nat.le_of_eq (histogram_size n xs))
    simpa using eq
  have first : xs.headD 0 ∈ xs := by cases xs <;> simp_all [Uniform]
  have alt : ∃ v ∈ xs, v ≠ xs.headD 0 := by
    by_cases all : ∀ v ∈ xs, v = xs.headD 0
    · exact False.elim (many (List.all_eq_true.mpr (fun i h => beq_iff_eq.mpr (all i h))))
    · grind
  obtain ⟨v,occurs,ne⟩ := alt
  let a := xs.headD 0
  have separate : [v,a].Nodup := by simp;exact ne
  unfold PM.active
  rw [← locations,List.filter_map,List.length_map]
  apply List.Nodup.length_le_of_subset separate
  intro j member
  have inside : j ∈ xs := by
    simp at member
    rcases member with rfl|rfl
    · exact occurs
    · exact first
  have within := source.2 j inside
  exact List.mem_filter.mpr ⟨List.mem_range.mpr within,decide_eq_true (occurrence.mpr ⟨within,inside⟩)⟩

theorem member_iff :
    ws ∈ rows hist budget ↔ ∃ s ∈ steps hist budget, ∃ d ∈ depths (mask s hist),
      PM.forced (mask s hist) hist d = ws := by
  simp only [rows,List.mem_reverse,member,List.mem_flatMap,family,List.mem_map]

theorem sub (hist : List Nat) (budget : Nat) : bank hist ⊆ rows hist budget := by
  intro ws chosen
  obtain ⟨d,legal,rfl⟩ := in_bank.mp chosen
  refine member_iff.mpr ⟨0,List.mem_cons_self ..,d,?_,PM.Gaps.unchanged hist d⟩
  simpa only [feasible,count_zero] using legal

theorem nested (hist : List Nat) {i j : Nat} (le : i ≤ j) :
    rows hist i ⊆ rows hist j := by
  intro ws picked
  obtain ⟨s,present,h⟩ := member_iff.mp picked
  exact member_iff.mpr ⟨s,((List.take_sublist_take_left le).cons_cons _).subset present,h⟩

theorem all (source : Source n xs) (many : Uniform xs ≠ true)
    (chosen : ws ∈ rows (histogram n xs) budget) : Model n xs ws := by
  obtain ⟨s,_,d,legal,rfl⟩ := member_iff.mp chosen
  obtain ⟨pos,hi,room⟩ := feasible.mp legal
  have hit := PM.Gaps.covers s (histogram n xs)
  have live := Nat.le_trans (two source many) (activeCount hit)
  obtain ⟨eq,fit,full,same⟩ := PM.forced_ok pos room live (histogram n xs)
  have ready := height fit.2 full hi
  refine ⟨eq.trans ((length ..).trans (histogram_size ..)),⟨Nat.le_of_eq ready,?_⟩,ready,?_⟩
  · exact fun _ m => Nat.le_trans (fit.2 _ m) hi
  · exact fun i h => (same i).mpr (hit _ (occurrence.mpr ⟨source.2 _ h,h⟩))

theorem includes (cap : hist.length ≤ 256) (s d : Nat) (fit : d ∈ depths (mask s hist)) :
    PM.forced (mask s hist) hist d ∈ rows hist 21 := by
  obtain ⟨k,hit,eq⟩ := covers_threshold hist s
  rw [eq] at fit ⊢
  rw [member_iff]
  exact ⟨k,by rwa [steps,List.take_of_length_le (byte_bound cap)],d,fit,rfl⟩

theorem attempts (hist : List Nat) (budget : Nat) :
    (rows hist budget).length ≤ 15*(budget+1) := by
  have many (ss : List Nat) : (ss.flatMap (family hist)).length ≤ 15*ss.length := by
    induction ss with
    | nil => simp
    | cons k ss ih =>
      have small : (family hist k).length ≤ 15 := by
        simp only [family,List.length_map,depths]
        exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range')
      rw [List.flatMap_cons,List.length_append,List.length_cons];omega
  rw [rows,List.length_reverse]
  refine Nat.le_trans (no_duplicates _).2 (Nat.le_trans (many _) ?_)
  rw [List.length_reverse,steps,List.length_cons,List.length_take];omega

end RCompress.Brotli.Write.Train.Extension
