import RCompress.Spec.HeaderArea

/-!
Knapsack over optional tree fields in reverse transmission order.
The state is exact occupancy, including zero. Zero means all processed
prices vanish and no suffix fields need transmission.
-/
namespace RCompress.Deflate.Describe.Joint

structure Choice where
  fields : List Nat
  price : Nat
  deriving Inhabited, Repr, DecidableEq, BEq

structure Valid (R : Tariff) (ws : List Nat) (budget : Nat) (x : Choice) : Prop where
  size : x.fields.length ≤ ws.length
  range : Small x.fields
  used : area x.fields = budget
  price : ∃ v, fees R ws x.fields = some v ∧ x.price = v + 3*x.fields.length

def Trimmed (budget : Nat) (x : Choice) := budget = 0 → x.fields = []

structure Exact (R : Tariff) (ws : List Nat) (budget : Nat) (result : Option Choice) : Prop where
  sound : ∀ x, result = some x → Valid R ws budget x ∧ Trimmed budget x
  cover : ∀ y, Valid R ws budget y → ∃ x, result = some x ∧ x.price ≤ y.price

abbrev Cells := Array (Option Choice)

def cell (t : Cells) (n : Nat) := t[n]?.join

def Correct (R : Tariff) (ws : List Nat) (t : Cells) :=
  ∀ j, j ≤ 128 → Exact R ws j (cell t j)

def extend (budget d fee : Nat) (x : Choice) :=
  if budget = 0 then Choice.mk [] (fee+x.price)
  else Choice.mk (d::x.fields) (fee+x.price+3)

variable {R : Tariff} {w budget d v : Nat} {ws : List Nat} {x y : Choice} {t : Cells}

theorem extended (small : d < 8) (fits : slot d ≤ budget) (cost : R w d = some v)
    (prior : Valid R ws (budget-slot d) x) (empty : Trimmed (budget-slot d) x) :
    Valid R (w::ws) budget (extend budget d v x) ∧ Trimmed budget (extend budget d v x) := by
  obtain ⟨len,ok,used,z,hz,eq⟩ := prior
  rw [extend]
  split
  next zero =>
    have none : d = 0 := by
      by_cases positive : 0 < d
      · have := nonempty positive;omega
      · omega
    have tail := empty (by omega)
    rw [tail] at hz eq
    subst d
    exact ⟨⟨Nat.zero_le _,by simp [Small],zero.symm,
      v+z,by simp [fees,cost,hz,plus],by simp [eq]⟩,fun _ => rfl⟩
  next positive =>
    refine ⟨⟨Nat.succ_le_succ len,List.forall_mem_cons.mpr ⟨small,ok⟩,?_,v+z,?_,?_⟩,
      fun eq => False.elim (positive eq)⟩
    · simp only [area_cons,used];omega
    · simp [fees,cost,hz,plus]
    · simp only [List.length_cons];omega

theorem extension_bound (valid : Valid R (w::ws) budget y) :
    ∃ d v tail, d < 8 ∧ slot d ≤ budget ∧ R w d = some v ∧
      Valid R ws (budget-slot d) tail ∧ (extend budget d v tail).price ≤ y.price := by
  cases y with
  | mk ds c =>
    obtain ⟨len,inRange,used,f,price,bill⟩ := valid
    cases ds with
    | nil =>
      change 0 = budget at used
      subst budget
      rw [fees] at price
      obtain ⟨a,b,first,second,rfl⟩ := plus_some.mp price
      exact ⟨0,a,⟨[],b⟩,by decide,Nat.le_refl _,first,
        ⟨Nat.zero_le _,by simp [Small],rfl,b,second,rfl⟩,by simp [extend] at bill ⊢;omega⟩
    | cons d ds =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp inRange
      simp only [fees,List.headD_cons,List.tail_cons] at price
      obtain ⟨a,b,first,second,rfl⟩ := plus_some.mp price
      simp only [area_cons] at used
      refine ⟨d,a,⟨ds,b+3*ds.length⟩,head,by omega,first,?_,?_⟩
      · exact ⟨Nat.le_of_succ_le_succ len,tail,
          show area ds = _ by omega,b,second,rfl⟩
      · simp only [List.length_cons] at bill
        rw [extend]
        split <;> simp only <;> omega

def tryWidth (f : Nat → Amount) (t : Cells) (budget d : Nat) : Option Choice := do
  if slot d ≤ budget then
    let v ← f d
    let x ← cell t (budget-slot d)
    return extend budget d v x
  else none

def advance (f : Nat → Amount) (t : Cells) (budget : Nat) :=
  ((List.range 8).filterMap (tryWidth f t budget)).minOn? Choice.price

theorem step (prior : Correct R ws t) (w : Nat) (live : budget ≤ 128) :
    Exact R (w::ws) budget (advance (R w) t budget) := by
  constructor
  · intro x hit
    obtain ⟨d,mem,run⟩ := List.mem_filterMap.mp (List.minOn?_mem hit)
    rw [tryWidth] at run
    split at run
    next fits =>
      obtain ⟨v,f,more⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨c,read,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨ok,trim⟩ := (prior _ (by omega : budget-slot d ≤ 128)).sound _ read
      exact extended (List.mem_range.mp mem) fits f ok trim
    next => contradiction
  · intro y valid
    obtain ⟨d,v,x,small,fits,cost,tail,bound⟩ := extension_bound valid
    obtain ⟨z,read,le⟩ := (prior _ (by omega : budget-slot d ≤ 128)).cover _ tail
    have mem : extend budget d v z ∈ (List.range 8).filterMap (tryWidth (R w) t budget) :=
      List.mem_filterMap.mpr ⟨d,List.mem_range.mpr small,by simp [tryWidth,fits,cost,read]⟩
    refine ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem mem) ?_⟩
    refine Nat.le_trans ?_ bound
    simp only [extend]
    split <;> simp only <;> omega

end RCompress.Deflate.Describe.Joint
