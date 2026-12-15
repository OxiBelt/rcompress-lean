import RCompress.Algorithms.Waves.HistoryEvents
import RCompress.Algorithms.Waves.WaveProfiles

namespace RCompress.LZ.Wave.Rebase.History

variable {α : Type} (g : Metric α)

/-- Address demand is exact, including the empty parse. -/
def At (ts : List Token) (menu : List Mode) (c : Nat) (x : α) :=
  ∃ xs, Program c ts xs ∧ demand xs = c ∧ g.Attained menu xs x

def Efficient (ts : List Token) (menu : List Mode) (hi c : Nat) (x : α) :=
  c ≤ hi ∧ At g ts menu c x ∧
    ∀ d y, At g ts menu d y → d ≤ c → g.le y x → d = c ∧ y = x

def Best (ts : List Token) (menu : List Mode) (c : Nat) (x : α) :=
  Attainable g c ts menu x ∧ ∀ y, Attainable g c ts menu y → g.le y x → y = x

def Fresh (ts : List Token) (menu : List Mode) (c : Nat) (x : α) :=
  ∀ d, d < c → ¬ Attainable g d ts menu x

variable {ts : List Token} {menu : List Mode} {hi c d : Nat} {x y : α}

theorem below : Attainable g c ts menu x ↔ ∃ d, d ≤ c ∧ At g ts menu d x := by
  constructor
  · rintro ⟨xs,ok,price⟩
    exact ⟨_,ok.bounded,xs,Bounds.adjust ok (Nat.le_refl _),rfl,price⟩
  · rintro ⟨d,le,xs,ok,eq,price⟩
    exact ⟨xs,Bounds.adjust ok (Nat.le_trans (Nat.le_of_eq eq) le),price⟩

theorem extend (hit : Attainable g d ts menu x) (le : d ≤ c) : Attainable g c ts menu x := by
  obtain ⟨xs,ok,price⟩ := hit
  exact ⟨xs,Bounds.adjust ok (Nat.le_trans ok.bounded le),price⟩

theorem equivalent : Efficient g ts menu hi c x ↔
    c ≤ hi ∧ Best g ts menu c x ∧ Fresh g ts menu c x := by
  constructor
  · rintro ⟨room,att,least⟩
    refine ⟨room,⟨(below g).mpr ⟨c,Nat.le_refl _,att⟩,?_⟩,?_⟩
    · intro y hit le
      obtain ⟨d,l,pair⟩ := (below g).mp hit
      exact (least d y pair l le).2
    · intro d lt hit
      obtain ⟨e,l,pair⟩ := (below g).mp hit
      have := (least e x pair (by omega) (g.refl _)).1
      omega
  · rintro ⟨room,⟨att,best⟩,fresh⟩
    obtain ⟨d,le,pair⟩ := (below g).mp att
    have tight : d = c := by
      by_cases h : d < c
      · exact (fresh d h ((below g).mpr ⟨_,Nat.le_refl _,pair⟩)).elim
      · omega
    subst d
    refine ⟨room,pair,?_⟩
    intro k y got low under
    have eq := best _ ((below g).mpr ⟨_,low,got⟩) under
    subst y
    by_cases lt : k < c
    · exact (fresh k lt ((below g).mpr ⟨_,Nat.le_refl _,got⟩)).elim
    · exact ⟨by omega,rfl⟩

end RCompress.LZ.Wave.Rebase.History

namespace RCompress.LZ.Wave.Rebase.History
open Bounds

variable {α : Type} (g : Metric α)

/-- Only ask about a price that is still efficient at the new cap. -/
def Prior (ts : List Token) (menu : List Mode) (c : Nat) (old : List (Label α)) :=
  ∀ x, Best g ts menu c x →
    (x ∈ old.map Label.price ↔ ∃ d, d < c ∧ Attainable g d ts menu x)

def rows (ts : List Token) (menu : List Mode) (c : Nat) :=
  Local.frontier g menu (Shortcut.program c ts)

variable {ts : List Token} {menu : List Mode} {hi c d w stop : Nat} {x : α}
    {p : Limits} {h out : Bytes}

theorem start (ts : List Token) (menu : List Mode) : Prior g ts menu (required ts) [] := by
  intro x _
  constructor
  · intro hit;contradiction
  · rintro ⟨d,lt,_,ok,_⟩
    exact (Nat.not_le_of_gt lt ok.required_le).elim

theorem exactRows (valid : Expands p h ts out) (room : required ts ≤ c) :
    x ∈ (rows g ts menu c).map Label.price ↔ Best g ts menu c x := by
  rw [rows,Local.frontier,Local.recovered g (Shortcut.accurate c valid)]
  exact Rebase.optimal g valid room x

theorem equal (valid : Expands p h ts out) (room : required ts ≤ c)
    (space : required ts ≤ d) (width : ∀ m ∈ menu, m.width ≤ w)
    (same : signature w c ts = signature w d ts) :
    Attainable g c ts menu x ↔ Attainable g d ts menu x := by
  rw [attainable g valid room,attainable g valid space]
  simp only [Metric.Attained,Shortcut.schedules same width]

theorem prior (valid : Expands p h ts out) (room : required ts ≤ c) (lt : c < stop)
    (width : ∀ m ∈ menu, m.width ≤ w) :
    Prior g ts menu (band w c stop ts).2 (rows g ts menu c) := by
  have ⟨_,lower,upper,high⟩ := safe (w := w) valid room lt
  intro x best
  rw [exactRows g valid room]
  constructor
  · intro h
    exact ⟨c,upper,h.1⟩
  · rintro ⟨d,early,att⟩
    refine ⟨?_,fun y hit => best.2 y (extend g hit (Nat.le_of_lt upper))⟩
    by_cases le : d ≤ c
    · exact extend g att le
    · have space : required ts ≤ d := by omega
      have same := (Bounds.exact valid room space (Nat.lt_of_lt_of_le early high)).mpr
        ⟨Nat.le_trans lower (Nat.le_of_not_ge le),early⟩
      exact (equal g valid room space width same).mpr att

theorem skipped (valid : Expands p h ts out) (room : required ts ≤ c)
    (active : c < stop) (lt : c < d) (upper : d < (band w c stop ts).2)
    (width : ∀ m ∈ menu, m.width ≤ w) : ¬ Efficient g ts menu hi d x := by
  intro hit
  obtain ⟨_,best,fresh⟩ := (equivalent g).mp hit
  have ⟨_,lower,_,high⟩ := safe (w := w) valid room active
  have space := Nat.le_trans room (Nat.le_of_lt lt)
  have same := (Bounds.exact valid room space (Nat.lt_of_lt_of_le upper high)).mpr
    ⟨Nat.le_trans lower (Nat.le_of_lt lt),upper⟩
  exact fresh c lt ((equal g valid room space width same).mpr best.1)

end RCompress.LZ.Wave.Rebase.History

namespace RCompress.LZ.Wave.Rebase.History

variable {α : Type} [DecidableEq α] (g : Metric α)
    {p : Limits} {h out : Bytes} {ts : List Token} {menu : List Mode}
    {hi c : Nat} {x : α} {old : List (Label α)}

def novel (old now : List (Label α)) :=
  let previous := old.map Label.price
  now.filter fun z => decide (z.price ∉ previous)

theorem filter (valid : Expands p h ts out) (room : required ts ≤ c)
    (le : c ≤ hi) (prior : Prior g ts menu c old) :
    x ∈ (novel old (rows g ts menu c)).map Label.price ↔ Efficient g ts menu hi c x := by
  rw [equivalent,novel,List.mem_map]
  constructor
  · rintro ⟨z,mem,rfl⟩
    obtain ⟨now,absent⟩ := List.mem_filter.mp mem
    have best := (exactRows g valid room).mp (List.mem_map.mpr ⟨_,now,rfl⟩)
    exact ⟨le,best,fun d lt hit => of_decide_eq_true absent ((prior _ best).mpr ⟨d,lt,hit⟩)⟩
  · rintro ⟨_,best,first⟩
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp ((exactRows g valid room).mpr best)
    refine ⟨_,List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩,rfl⟩
    intro hit
    obtain ⟨d,lt,was⟩ := (prior _ best).mp hit
    exact first d lt was

end RCompress.LZ.Wave.Rebase.History
