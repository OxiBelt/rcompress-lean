import RCompress.Algorithms.Waves.WaveLimits

namespace RCompress.LZ.Wave

abbrev Fee := Mode → Nat

def bill (f : Fee) (ts : List Task) := (ts.map fun t => f t.mode).sum

def Best (menu : List Mode) (f : Fee) (xs : List Op) (ts : List Task) :=
  Schedule menu xs ts ∧ ∀ other, Schedule menu xs other → bill f ts ≤ bill f other

def fits (m : Mode) (xs : List Op) :=
  decide (0 < xs.length ∧ xs.length ≤ m.width) && (power (compile xs) m.stages).all ready

theorem fits_iff (m : Mode) (xs : List Op) : fits m xs ↔ Allows m xs := by
  simp only [fits,Allows,Bool.and_eq_true,decide_eq_true_eq,exact_iff,and_assoc]

/-- A small-input oracle. Try all widths under each mode and run the
    actual descriptor substitutions afresh on every attempted piece. -/
def enumerate (menu : List Mode) (xs : List Op) : Nat → List (List Task)
  | 0 => if xs.isEmpty then [[]] else []
  | fuel+1 =>
    if xs.isEmpty then [[]] else
      menu.flatMap fun m => (List.range xs.length).flatMap fun i =>
        if fits m (xs.take (i+1)) then
          (enumerate menu (xs.drop (i+1)) fuel).map (⟨m,i+1⟩ :: ·)
        else []

def allPlans (menu : List Mode) (xs : List Op) := enumerate menu xs xs.length

variable {xs : List Op} {menu : List Mode} {steps : List Task} {fuel : Nat}

theorem empty : Schedule menu [] steps ↔ steps = [] := by
  constructor
  · intro h
    generalize eq : ([] : List Op) = as at h
    cases h with
    | nil => rfl
    | issue _ live _ =>
      have x := live.1
      have z := (List.append_eq_nil_iff.mp eq.symm).1
      rw [z,List.length_nil] at x;omega
  · rintro rfl;exact .nil

theorem listed (hit : steps ∈ enumerate menu xs fuel) : Schedule menu xs steps := by
  induction fuel generalizing xs steps with
  | zero =>
    rw [enumerate] at hit
    split at hit
    next yes =>
      obtain rfl := List.isEmpty_iff.mp yes
      exact empty.mpr (List.mem_singleton.mp hit)
    next => contradiction
  | succ fuel ih =>
    rw [enumerate] at hit
    split at hit
    next yes =>
      obtain rfl := List.isEmpty_iff.mp yes
      exact empty.mpr (List.mem_singleton.mp hit)
    next =>
      obtain ⟨m,mem,got⟩ := List.mem_flatMap.mp hit
      obtain ⟨i,index,more⟩ := List.mem_flatMap.mp got
      split at more
      next fit =>
        obtain ⟨tail,ok,rfl⟩ := List.mem_map.mp more
        have all := Schedule.issue mem ((fits_iff ..).mp fit) (ih ok)
        have lt := List.mem_range.mp index
        rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at all
        exact all
      next => contradiction

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {xs : List Op} {menu : List Mode} {steps : List Task} {fuel : Nat}

theorem found (ok : Schedule menu xs steps) (enough : steps.length ≤ fuel) :
    steps ∈ enumerate menu xs fuel := by
  induction ok generalizing fuel with
  | nil => cases fuel <;> simp [enumerate]
  | @issue x y m more yes limit later ih =>
    have pos := limit.1
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have nonempty : ¬ (x++y).isEmpty = true := by
        rw [List.isEmpty_iff,List.append_eq_nil_iff]
        exact fun h => (List.length_pos_iff.mp pos) h.1
      rw [enumerate,ite_eq_right nonempty,List.mem_flatMap]
      refine ⟨m,yes,List.mem_flatMap.mpr ⟨x.length-1,List.mem_range.mpr ?_,?_⟩⟩
      · rw [List.length_append];omega
      · rw [Nat.sub_add_cancel pos,List.take_left,ite_eq_left ((fits_iff ..).mpr limit),
          List.drop_left]
        exact List.mem_map.mpr ⟨more,ih (Nat.le_of_succ_le_succ enough),rfl⟩

theorem plans : steps ∈ allPlans menu xs ↔ Schedule menu xs steps :=
  ⟨listed,fun h => found h h.count.2⟩

theorem appended (f : Fee) (a b : List Task) : bill f (a++b) = bill f a + bill f b := by
  simp [bill]

def best (f : Fee) (pool : List (List Task)) : Option (List Task) :=
  if h : pool = [] then none else some (pool.minOn (bill f) h)

theorem minimum {f : Fee} {pool : List (List Task)} (ne : pool ≠ []) :
    ∃ choice, best f pool = some choice ∧ choice ∈ pool ∧
      ∀ candidate ∈ pool, bill f choice ≤ bill f candidate :=
  ⟨_,dite_eq_right ne,List.minOn_mem,fun _ h => List.apply_minOn_le_of_mem h⟩

def oracle (menu : List Mode) (f : Fee) (xs : List Op) := best f (allPlans menu xs)

theorem solvedByOracle (menu : List Mode) (f : Fee) (xs : List Op) :
    match oracle menu f xs with
    | none => ∀ ts, ¬Schedule menu xs ts
    | some ts => Best menu f xs ts := by
  by_cases h : allPlans menu xs = []
  · simp only [oracle,best,h,dite_true]
    intro ts ok
    have := plans.mpr ok
    rw [h] at this;contradiction
  · obtain ⟨ts,eq,mem,optimal⟩ := minimum (f := f) h
    rw [oracle,eq]
    exact ⟨plans.mp mem,fun candidate valid => optimal candidate (plans.mpr valid)⟩

end RCompress.LZ.Wave
