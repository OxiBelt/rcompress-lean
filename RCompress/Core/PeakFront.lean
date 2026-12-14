import RCompress.Core.PeakSchedule

namespace RCompress.SeriesCost

variable {α : Type} {price : α → Bill} {xs : List α} {rows : List (List α)} {c : Bill}

def ceilings (price : α → Bill) (rows : List (List α)) :=
  0 :: rows.flatten.map (fun x => (price x).peak)

theorem hits (price : α → Bill) (ok : Uses rows xs) :
    (bill price xs).peak ∈ ceilings price rows := by
  induction ok with
  | nil => exact List.mem_cons_self
  | @cons x xs row rows mem _ ih =>
    rw [bill,plus,ceilings]
    simp only [List.flatten_cons,List.map_append,List.mem_cons,List.mem_append]
    by_cases le : (price x).peak ≤ (bill price xs).peak
    · rw [Nat.max_eq_right le]
      rcases List.mem_cons.mp ih with zero|tail
      · exact .inl zero
      · exact .inr (.inr tail)
    · rw [Nat.max_eq_left (by omega)]
      exact .inr (.inl (List.mem_map.mpr ⟨x,mem,rfl⟩))

def points (price : α → Bill) (rows : List (List α)) :=
  ((ceilings price rows).filterMap fun w =>
    (schedule price w rows).map (bill price)).eraseDups

theorem points_iff : c ∈ points price rows ↔ Efficient price rows c := by
  rw [points,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨_,_,got⟩
    obtain ⟨xs,yes,rfl⟩ := Option.map_eq_some_iff.mp got
    exact selected yes
  · intro yes
    obtain ⟨xs,ok,eq⟩ := yes.1
    exact ⟨c.peak,by rw [← eq]; exact hits price ok,exact.mpr yes⟩

theorem unique (xs : List Bill) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons,List.mem_eraseDups]
    exact ⟨by simp,unique _⟩
termination_by xs.length
decreasing_by
  rw [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem no_more (xs : List Bill) : xs.eraseDups.length ≤ xs.length :=
  (unique xs).length_le_of_subset (fun _ mem => List.mem_eraseDups.mp mem)

theorem point_count (price : α → Bill) (rows : List (List α)) :
    (points price rows).length ≤ 1 + (rows.map List.length).sum := by
  refine Nat.le_trans (no_more _) (Nat.le_trans (List.length_filterMap_le ..) ?_)
  simp only [ceilings,List.length_cons,List.length_map,List.length_flatten]; omega

def least (price : α → Bill) : List α → Nat
  | [] => 0
  | [x] => (price x).peak
  | x :: y :: xs => min (price x).peak (least price (y::xs))

def floor (price : α → Bill) : List (List α) → Nat
  | [] => 0
  | row :: rest => max (least price row) (floor price rest)

theorem lower {x : α} (price : α → Bill) (mem : x ∈ xs) :
    least price xs ≤ (price x).peak := by
  induction xs using least.induct with
  | case1 => contradiction
  | case2 y =>
    have := List.mem_singleton.mp mem
    subst y
    exact Nat.le_refl _
  | case3 y z ys ih =>
    rw [least]
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Nat.min_le_left ..
    · exact Nat.le_trans (Nat.min_le_right ..) (ih tail)

theorem exists_least {x : α} (price : α → Bill) (mem : x ∈ xs) :
    ∃ y ∈ xs, (price y).peak = least price xs := by
  induction xs using least.induct generalizing x with
  | case1 => contradiction
  | case2 y => exact ⟨y,by simp,rfl⟩
  | case3 y z ys ih =>
    rw [least]
    by_cases le : (price y).peak ≤ least price (z::ys)
    · exact ⟨y,by simp,Nat.min_eq_left le |>.symm⟩
    · obtain ⟨t,atT,e⟩ := ih (x := z) List.mem_cons_self
      exact ⟨t,List.mem_cons_of_mem _ atT,by rwa [Nat.min_eq_right (by omega)]⟩

theorem lower_global (price : α → Bill) (ok : Uses rows xs) :
    floor price rows ≤ (bill price xs).peak := by
  induction ok with
  | nil => exact Nat.le_refl _
  | cons mem _ ih => have := lower price mem; simp only [floor,bill,plus]; omega

theorem witness (price : α → Bill) (ok : Uses rows xs) :
    ∃ ys, Uses rows ys ∧ (bill price ys).peak = floor price rows := by
  induction ok with
  | nil => exact ⟨_,.nil,rfl⟩
  | cons mem _ ih =>
    obtain ⟨y,hit,e⟩ := exists_least price mem
    obtain ⟨tail,used,h⟩ := ih
    exact ⟨_,.cons hit used,by rw [bill,plus,floor]; simp [e,h]⟩

end RCompress.SeriesCost
