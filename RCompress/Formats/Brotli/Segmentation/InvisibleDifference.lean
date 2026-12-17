import RCompress.Formats.Brotli.Segmentation.UniqueCardinalities

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- A fourth octet may be invisible to Ferment. Each of the first
    three starts can be entered directly by choosing its initial counter. -/
def hidden (p : Nat) :=
  decide (digit 5 p 0 < 2 ∧ digit 5 p 1 ≠ 1 ∧ digit 5 p 2 ≠ 0)

def arrives (xs : Bytes) := (List.range 3).any fun q => (flags .ferment q xs)[3]?.getD false

def eraseLast (i : Nat) :=
  if i ≥ 500 ∧ hidden (i-500) then i-500 else i

def representatives := (List.range 625).filter fun i => eraseLast i == i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem omissions :
    (∀ p : Fin 125, hidden p.val = !arrives (sample p.val) ∧
      (hidden p.val → signature (sample (p.val+500)) = signature (sample p.val))) ∧
    representatives.length = 593 ∧ ((List.range 125).filter hidden).length = 32 := by
  decide +kernel

theorem canon {i : Nat} (lt : i < 625) :
    eraseLast i ∈ representatives ∧ signature (sample (eraseLast i)) = signature (sample i) := by
  unfold representatives
  rw [List.mem_filter,List.mem_range,beq_iff_eq]
  by_cases cond : i ≥ 500 ∧ hidden (i-500)
  · have eq : eraseLast i = i-500 := by rw [eraseLast,ite_eq_left cond]
    have low : i-500 < 125 := by omega
    have same := ((omissions.1 ⟨i-500,low⟩).2 cond.2).symm
    change signature (sample (i-500)) = signature (sample (i-500+500)) at same
    rw [Nat.sub_add_cancel cond.1] at same
    rw [eq]
    refine ⟨⟨by omega,?_⟩,same⟩
    rw [eraseLast,ite_eq_right (by omega)]
  · have e : eraseLast i = i := by rw [eraseLast,ite_eq_right cond]
    rw [e,e]
    exact ⟨⟨lt,rfl⟩,rfl⟩

theorem spare {α : Type} {xs : List α} (bad : ¬xs.Nodup) :
    ∃ ys, xs ⊆ ys ∧ ys.length < xs.length := by
  induction xs with
  | nil => exact (bad .nil).elim
  | cons x xs ih =>
    by_cases again : x ∈ xs
    · exact ⟨xs,fun _ h => (List.mem_cons.mp h).elim
        (fun e => e.symm ▸ again) id,by simp⟩
    obtain ⟨ys,sub,small⟩ := ih (fun ok => bad (List.nodup_cons.mpr ⟨again,ok⟩))
    exact ⟨x::ys,fun y mem => List.mem_cons.mpr
      ((List.mem_cons.mp mem).imp_right (fun h => sub h)),by simpa⟩

theorem noExtra {xs ys : List Nat} (cover : xs ⊆ ys) (unique : xs.Nodup)
    (a : xs.length = 593) (b : ys.length = 593) : ys.Nodup := by
  by_cases done : ys.Nodup
  · exact done
  obtain ⟨tail,mem,lt⟩ := spare done
  have cap : xs.length ≤ tail.length :=
    unique.length_le_of_subset (l₂ := tail) (fun _ h => mem (cover h))
  omega


theorem classCoverage (f : Bytes → Nat) (a : List Nat)
    (select : ∀ i, i < 625 → ∃ j ∈ a, f (sample j) = f (sample i)) :
    (samples.map f).eraseDups ⊆ a.map (f ∘ sample) := by
  intro k mem
  rw [List.mem_eraseDups,List.mem_map] at mem
  obtain ⟨xs,h,rfl⟩ := mem
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,inList,eq⟩ := select i (List.mem_range.mp m)
  exact List.mem_map.mpr ⟨j,inList,eq⟩

theorem noOthers : (representatives.map (fingerprint ∘ sample)).Nodup := by
  apply noExtra (xs := fullBook) (ys := (representatives.map (fingerprint ∘ sample)))
  · refine classCoverage fingerprint representatives ?_
    intro i h
    exact ⟨_,(canon h).1,(fingerprintEq _ _).mpr (canon h).2⟩
  · exact unique (samples.map fingerprint)
  · exact pairCount
  · rw [List.length_map]
    exact omissions.2.1

theorem notRepeated {f : Nat → Nat} {xs : List Nat}
    (ok : (xs.map f).Nodup) {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : f a = f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x ys ih =>
    rw [List.map_cons,List.nodup_cons] at ok
    rcases List.mem_cons.mp ha with rfl|left
    · rcases List.mem_cons.mp hb with rfl|right
      · rfl
      · exact (ok.1 (List.mem_map.mpr ⟨_,right,eq.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl|right
      · exact (ok.1 (List.mem_map.mpr ⟨_,left,eq⟩)).elim
      · exact ih ok.2 left right

theorem partitionIff (decode : Nat → Bytes) {f : Bytes → Nat}
    {shape : Bytes → Nat × Nat} {values : List Nat}
    (same : ∀ x y, f x = f y ↔ shape x = shape y)
    (uniq : (values.map (f ∘ decode)).Nodup)
    {g : Nat → Nat} {i j : Nat}
    (hx : g i ∈ values ∧ shape (decode (g i)) = shape (decode i))
    (hy : g j ∈ values ∧ shape (decode (g j)) = shape (decode j)) :
    shape (decode i) = shape (decode j) ↔ g i = g j := by
  rw [← hx.2,← hy.2,← same]
  exact ⟨notRepeated uniq hx.1 hy.1,fun h => by rw [h]⟩

theorem aliases {i j : Nat} (a : i < 625) (b : j < 625) :
    signature (sample i) = signature (sample j) ↔ eraseLast i = eraseLast j :=
  partitionIff sample (f := fingerprint) (shape := signature) (values := representatives)
    (g := eraseLast) (i := i) (j := j) fingerprintEq noOthers (canon a) (canon b)

theorem loss :
    Joint.paired (sample 0) = Joint.paired (sample 1) ∧ masks (sample 0) ≠ masks (sample 1) ∧
    Joint.paired (sample 0) ≠ Joint.paired (sample 125) ∧ masks (sample 0) = masks (sample 125) ∧
    signature (sample 25) = signature (sample 525) := by decide +kernel

end Tile

end RCompress.Brotli.Segment
