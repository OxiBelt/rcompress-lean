import RCompress.Algorithms.Waves.IssueLatency

namespace RCompress.LZ.Wave.Rebase.Delay

def narrow (b : Nat) (m : Mode) : Mode := ⟨min m.width (b+1),m.stages⟩

def options (b : Nat) (menu : List Mode) := menu.map (narrow b)

def origins (b : Nat) (menu : List Mode) (m : Mode) :=
  menu.filter fun x => decide (narrow b x = m)

def original (b : Nat) (menu : List Mode) (f : Fee) (m : Mode) :=
  let xs := origins b menu m
  if h : xs = [] then m else xs.minOn f h

def fee (b : Nat) (menu : List Mode) (f : Fee) : Fee := fun m => f (original b menu f m)

def mapTasks (convert : Mode → Mode) (ts : List Task) :=
  ts.map fun t => Task.mk (convert t.mode) t.lanes

variable {menu : List Mode} {f : Fee} {m : Mode} {b : Nat} {xs : List Op}

theorem source (mem : m ∈ options b menu) (f : Fee) :
    original b menu f m ∈ menu ∧ narrow b (original b menu f m) = m ∧
      ∀ t ∈ menu, narrow b t = m → fee b menu f m ≤ f t := by
  have valid (x : Mode) : x ∈ origins b menu m ↔ x ∈ menu ∧ narrow b x = m := by
    simp [origins]
  obtain ⟨t,hit,eq⟩ := List.mem_map.mp mem
  have yes := (valid t).mpr ⟨hit,eq⟩
  have ne : origins b menu m ≠ [] := by intro no;rw [no] at yes;contradiction
  have best : original b menu f m ∈ origins b menu m := by
    simp only [original,dite_eq_right ne];exact List.minOn_mem
  have ⟨one,two⟩ := (valid _).mp best
  refine ⟨one,two,?_⟩
  intro z live target
  simp only [fee,original,dite_eq_right ne]
  exact List.apply_minOn_le_of_mem ((valid z).mpr ⟨live,target⟩)

theorem allows : Allows (narrow b m) xs ↔ Allows m xs ∧ xs.length ≤ b+1 := by
  simp only [Allows,narrow,Nat.le_min]
  exact ⟨fun ⟨a,⟨b,c⟩,d⟩ => ⟨⟨a,b,d⟩,c⟩,fun ⟨⟨a,b,d⟩,c⟩ => ⟨a,⟨b,c⟩,d⟩⟩

end RCompress.LZ.Wave.Rebase.Delay

namespace RCompress.LZ.Wave.Rebase.Delay

variable {menu : List Mode} {f : Fee} {b : Nat} {xs : List Op} {ts : List Task}

theorem down (yes : Schedule menu xs ts) (lag : Buffer.lag ts ≤ b) (f : Fee) :
    Schedule (options b menu) xs (mapTasks (narrow b) ts) ∧
    bill (fee b menu f) (mapTasks (narrow b) ts) ≤ bill f ts := by
  induction yes with
  | nil => exact ⟨.nil,Nat.le_refl _⟩
  | @issue a rest m later mem allow _ ih =>
    rw [Buffer.lag,Nat.max_le] at lag
    have small : a.length ≤ b+1 := by dsimp only at lag;omega
    have hit : narrow b m ∈ options b menu := List.mem_map.mpr ⟨m,mem,rfl⟩
    obtain ⟨valid,le⟩ := ih lag.2
    exact ⟨.issue hit (allows.mpr ⟨allow,small⟩) valid,
      Nat.add_le_add ((source hit f).2.2 m mem rfl) le⟩

theorem up (yes : Schedule (options b menu) xs ts) (f : Fee) :
    let out := mapTasks (original b menu f) ts
    Schedule menu xs out ∧ Buffer.lag out ≤ b ∧ bill f out = bill (fee b menu f) ts := by
  induction yes with
  | nil => exact ⟨.nil,Nat.zero_le _,rfl⟩
  | @issue a rest m later mem allow _ ih =>
    obtain ⟨hit,eq,_⟩ := source mem f
    have ⟨valid,small⟩ := (allows (xs := a) (b := b) (m := original b menu f m)).mp (by rw [eq];exact allow)
    obtain ⟨live,lag,price⟩ := ih
    refine ⟨.issue hit valid live,Nat.max_le.mpr ⟨?_,lag⟩,?_⟩
    · exact show a.length - 1 ≤ b by omega
    · exact congrArg (fun x => f (original b menu f m) + x) price

/-- Clipping widths can alias physical modes with unequal prices. -/
theorem collision :
    let a := Mode.mk 8 1
    let z := Mode.mk 16 1
    let f : Fee := fun m => 32-m.width
    narrow 3 a = narrow 3 z ∧
      fee 3 [a,z] f (narrow 3 a) = 16 ∧
      f (narrow 3 a) = 28 ∧ original 3 [a,z] f (narrow 3 a) = z := by decide +kernel

end RCompress.LZ.Wave.Rebase.Delay

namespace RCompress.LZ.Wave.Rebase.Delay

def Possible (ts : List Token) (menu : List Mode) (f : Fee) (b budget cap : Nat) :=
  ∃ xs, Program cap ts xs ∧ ∃ us, Schedule menu xs us ∧
    Buffer.lag us ≤ b ∧ bill f us ≤ budget

def Observed (h : Bytes) (ts : List Token) (menu : List Mode) (f : Fee) (b budget cap : Nat) :=
  ∃ xs, Program cap ts xs ∧ ∃ us, Schedule menu xs us ∧
    Buffer.Meets menu cap h xs us b ∧ bill f us ≤ budget

variable {ts : List Token} {menu : List Mode} {f : Fee} {budget cap b : Nat}

theorem possible : Possible ts menu f b budget cap ↔
    Within ts (options b menu) (fee b menu f) budget cap := by
  constructor
  · rintro ⟨xs,ok,us,valid,limit,paid⟩
    obtain ⟨yes,le⟩ := down valid limit f
    exact ⟨xs,ok,_,yes,Nat.le_trans le paid⟩
  · rintro ⟨xs,ok,us,valid,paid⟩
    obtain ⟨yes,limit,price⟩ := up valid f
    exact ⟨xs,ok,_,yes,limit,Nat.le_trans (Nat.le_of_eq price) paid⟩

theorem exact {p : Limits} {h out : Bytes} (valid : Expands p h ts out) :
    Observed h ts menu f b budget cap ↔ Within ts (options b menu) (fee b menu f) budget cap := by
  rw [← possible]
  constructor
  · rintro ⟨xs,ok,us,legal,hit,paid⟩
    exact ⟨xs,ok,us,legal,(Buffer.exact legal ok.bounded (ok.read valid)).mp hit,paid⟩
  · rintro ⟨xs,ok,us,legal,hit,paid⟩
    exact ⟨xs,ok,us,legal,(Buffer.exact legal ok.bounded (ok.read valid)).mpr hit,paid⟩

end RCompress.LZ.Wave.Rebase.Delay
