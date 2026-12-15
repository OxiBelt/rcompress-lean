import RCompress.Algorithms.Waves.WaveFrontier

namespace RCompress.LZ.Wave.Profile

abbrev Price := Nat × Nat

def pair (peak : Bool) : Metric Price where
  start := (0,0)
  step x m := (x.1+1,if peak then max x.2 m.stages else x.2+m.stages)
  le a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  decideLe := fun _ _ => inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := by intro a b c l r;omega
  equal := by intro a b l r;exact Prod.ext (by omega) (by omega)
  monotone := by intro a b h m;dsimp only;split <;> omega
  grows := by intro a m;dsimp only;split <;> omega

def total := pair false
def depth := pair true
def menu (r : Nat) := (List.range (r+1)).map fun j => Mode.mk (2^r) j
def run (n : Nat) := List.replicate n (Op.back 1)

def profile (g : Metric Price) (r : Nat) (xs : List Op) :=
  (g.solve (menu r) xs).map Label.price

theorem options {r : Nat} {m : Mode} :
    m ∈ menu r ↔ m.width = 2^r ∧ m.stages ≤ r := by
  rw [menu,List.mem_map]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨rfl,Nat.le_of_lt_succ (List.mem_range.mp h)⟩
  · rintro ⟨e,le⟩
    exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le le),by rw [← e]⟩

theorem score (ts : List Task) :
    total.score ts = (ts.length,(ts.map (fun a => a.mode.stages)).sum) := by
  obtain ⟨ys,rfl⟩ : ∃ ys : List Task, ts = ys.reverse :=
    ⟨ts.reverse,(List.reverse_reverse ts).symm⟩
  induction ys with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨m,n⟩ := t
    rw [List.reverse_cons,Metric.next,ih,List.length_append,List.map_append,List.sum_append]
    rfl

theorem issues (peak : Bool) (ts : List Task) : ((pair peak).score ts).1 = ts.length := by
  obtain ⟨ys,rfl⟩ : ∃ ys : List Task, ts = ys.reverse :=
    ⟨ts.reverse,(List.reverse_reverse ts).symm⟩
  induction ys with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨m,n⟩ := t
    rw [List.reverse_cons,Metric.next,List.length_append]
    exact congrArg Nat.succ ih

def weighted (a b : Nat) (x : Price) := a*x.1+b*x.2

theorem four :
    total.Efficient (menu 2) (run 4) (3,1) ∧
    total.Attained (menu 2) (run 4) (1,2) ∧ total.Attained (menu 2) (run 4) (4,0) := by
  refine ⟨(total.optimal).mp (by decide +kernel),?_,?_⟩
  · exact ⟨[⟨⟨4,2⟩,4⟩],plans.mp (by decide +kernel),rfl⟩
  · exact ⟨List.replicate 4 ⟨⟨4,0⟩,1⟩,plans.mp (by decide +kernel),rfl⟩

theorem unsupported (a b : Nat) (pos : 0 < a+b) :
    ∃ q, total.Attained (menu 2) (run 4) q ∧ weighted a b q < weighted a b (3,1) := by
  by_cases h : b ≤ a
  · exact ⟨_,four.2.1,by simp only [weighted];omega⟩
  · exact ⟨_,four.2.2,by simp only [weighted];omega⟩

end RCompress.LZ.Wave.Profile

namespace RCompress.LZ.Wave.Profile

variable {peak : Bool} {r : Nat} {xs : List Op} {x : Price}

theorem exact : x ∈ profile (pair peak) r xs ↔
    (pair peak).Efficient (menu r) xs x := (pair peak).optimal

theorem unique (peak : Bool) (r : Nat) (xs : List Op) :
    ((profile (pair peak) r xs).map Prod.fst).Nodup ∧
    ((profile (pair peak) r xs).map Prod.snd).Nodup := by
  have h := ((pair peak).computed (menu r) xs).2
  simp only [profile,List.Nodup,List.pairwise_map]
  constructor <;> refine h.imp ?_
  all_goals
    intro a b apart
    change (¬(a.price.1 ≤ b.price.1 ∧ a.price.2 ≤ b.price.2)) ∧
      (¬(b.price.1 ≤ a.price.1 ∧ b.price.2 ≤ a.price.2)) at apart
    omega

theorem range (mem : x ∈ profile (pair peak) r xs) :
    rounds (2^r) xs.length ≤ x.1 ∧ x.1 ≤ xs.length := by
  obtain ⟨ts,ok,rfl⟩ := (exact.mp mem).1
  rw [issues]
  exact ⟨tasksMin (Nat.pow_pos (by decide))
    (fun _ h => Nat.le_of_eq (options.mp h).1) ok,ok.count.2⟩

theorem count {n : Nat} (cap : ∀ x ∈ profile (pair peak) r xs, x.2 ≤ n) :
    (profile (pair peak) r xs).length ≤ n+1 := by
  have sub : (profile (pair peak) r xs).map Prod.snd ⊆ List.range (n+1) := by
    intro k mem
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (Nat.lt_succ_of_le (cap _ h))
  have := (unique peak r xs).2.length_le_of_subset sub
  rwa [List.length_map,List.length_range] at this

theorem depthBound {ts : List Task} (ok : Schedule (menu r) xs ts) :
    (depth.score ts).2 ≤ r := by
  have run (ms : List Mode) (allowed : ∀ m ∈ ms, m ∈ menu r) (x : Price) (le : x.2 ≤ r) :
      (ms.foldl depth.step x).2 ≤ r := by
    induction ms generalizing x with
    | nil => exact le
    | cons m ms ih =>
      obtain ⟨inSet,more⟩ := List.forall_mem_cons.mp allowed
      exact ih more _ (Nat.max_le.mpr ⟨le,(options.mp inSet).2⟩)
  have member : ∀ m ∈ ts.map Task.mode, m ∈ menu r := by
    induction ok with
    | nil => simp
    | issue yes _ _ ih => rw [List.map_cons,List.forall_mem_cons];exact ⟨yes,ih⟩
  exact run _ member depth.start (Nat.zero_le _)

theorem peaks (r : Nat) (xs : List Op) : (profile depth r xs).length ≤ r+1 := by
  apply count
  intro p h
  obtain ⟨ts,valid,rfl⟩ := (depth.optimal.mp h).1
  exact depthBound valid

end RCompress.LZ.Wave.Profile
