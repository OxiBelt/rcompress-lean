import RCompress.Algorithms.Waves.WaveOrder

namespace RCompress.LZ.Wave.Metric

variable {α : Type} (g : Metric α)

def Valid (menu : List Mode) (xs : List Op) (e : Nat) (x : Label α) :=
  Schedule menu (xs.take e) x.tasks ∧ x.price = g.score x.tasks

structure Complete (menu : List Mode) (xs : List Op) (e : Nat) (rows : List (Label α)) : Prop where
  valid : ∀ x ∈ rows, g.Valid menu xs e x
  cover : ∀ ts, Schedule menu (xs.take e) ts → ∃ y ∈ rows, g.le y.price (g.score ts)

def frontier (menu : List Mode) (xs : List Op) (e : Nat) (rows : List (Label α)) :=
  g.Complete menu xs e rows ∧ rows.Pairwise g.apart

def mark (x : Label α) (m : Mode) (n : Nat) :=
  Label.mk (g.step x.price m) (⟨m,n⟩::x.rev)

abbrev Get (α : Type) := Nat → List (Label α)

def extend (m : Mode) (e : Nat) (get : Get α) (i : Nat) :=
  if i < e then (get i).map (fun x => g.mark x m (e-i)) else []

def propose (menu : List Mode) (xs : List Op) (e : Nat) (get : Get α) :=
  menu.flatMap (fun m => g.extend m e get (earliest xs m e))

def base : List (Label α) := [⟨g.start,[]⟩]

variable {menu : List Mode} {xs : List Op} {e : Nat} {rows : List (Label α)}
    {get : Get α}

theorem initial (menu : List Mode) (xs : List Op) : g.frontier menu xs 0 g.base := by
  refine ⟨⟨?_,?_⟩,by simp [base]⟩
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨.nil,rfl⟩
  · intro ts valid
    rw [List.take_zero] at valid
    obtain rfl := empty.mp valid
    exact ⟨_,List.mem_cons_self,g.refl _⟩

theorem cleaned (ok : g.Complete menu xs e rows) :
    g.frontier menu xs e (g.prune rows) := by
  obtain ⟨hit,okRows⟩ := g.trimmed rows
  refine ⟨⟨fun x mem => ok.valid x (hit.sub mem),?_⟩,okRows⟩
  intro ts yes
  obtain ⟨x,h,le⟩ := ok.cover ts yes
  obtain ⟨y,mem,lower⟩ := hit.reach x h
  exact ⟨_,mem,g.trans lower le⟩

theorem stepRows (pos : 0 < e) (endAt : e ≤ xs.length)
    (past : ∀ j, j < e → g.Complete menu xs j (get j)) :
    g.Complete menu xs e (g.propose menu xs e get) := by
  constructor
  · intro x hit
    obtain ⟨m,yes,found⟩ := List.mem_flatMap.mp hit
    rw [extend] at found
    split at found
    next ok =>
      obtain ⟨z,seen,rfl⟩ := List.mem_map.mp found
      obtain ⟨head,price⟩ := (past _ ok).valid _ seen
      have eq : (g.mark z m (e-earliest xs m e)).tasks =
          z.tasks++[⟨m,e-earliest xs m e⟩] := List.reverse_cons
      refine ⟨by rw [eq];exact finishAt head yes endAt (Nat.le_refl _) ok,?_⟩
      rw [eq,g.next,mark,price]
    next => contradiction
  · intro ts legal
    obtain ⟨m,yes,pre,lt,valid,le⟩ := g.reduce legal pos endAt
    obtain ⟨z,seen,low⟩ := (past _ lt).cover pre valid
    refine ⟨g.mark z m (e-earliest xs m e),?_,g.trans (g.monotone low m) le⟩
    apply List.mem_flatMap.mpr
    exact ⟨m,yes,by rw [extend,ite_eq_left lt];exact List.mem_map.mpr ⟨_,seen,rfl⟩⟩

end RCompress.LZ.Wave.Metric

namespace RCompress.LZ.Wave.Metric

abbrev Table (α : Type) := Array (List (Label α))

variable {α : Type} (g : Metric α)

def readAt (q : Table α) (i : Nat) := q[i]?.getD []

def table (menu : List Mode) (xs : List Op) : Nat → Table α
  | 0 => #[g.base]
  | e+1 =>
    let old := table menu xs e
    old.push (g.prune (g.propose menu xs (e+1) (readAt old)))

def solve (menu : List Mode) (xs : List Op) :=
  readAt (g.table menu xs xs.length) xs.length

def Attained (menu : List Mode) (xs : List Op) (p : α) :=
  ∃ ts, Schedule menu xs ts ∧ g.score ts = p

def Efficient (menu : List Mode) (xs : List Op) (p : α) :=
  g.Attained menu xs p ∧ ∀ q, g.Attained menu xs q → g.le q p → q = p

theorem size (menu : List Mode) (xs : List Op) (e : Nat) :
    (g.table menu xs e).size = e+1 := by
  induction e with
  | zero => rfl
  | succ e ih => rw [table,Array.size_push,ih]

variable {menu : List Mode} {xs : List Op} {e i : Nat} {x : Label α}

theorem certified (menu : List Mode) (fit : e ≤ xs.length) (le : i ≤ e) :
    g.frontier menu xs i (readAt (g.table menu xs e) i) := by
  induction e generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact g.initial _ _
  | succ e ih =>
    rw [readAt,table,Array.getElem?_push,size]
    split
    next eq =>
      subst i
      exact g.cleaned (g.stepRows (Nat.succ_pos _) fit
        (fun j lt => (ih (i := j) (by omega) (by omega)).1))
    next => exact ih (by omega) (by omega)

theorem computed (menu : List Mode) (xs : List Op) :
    g.frontier menu xs xs.length (g.solve menu xs) :=
  g.certified menu (Nat.le_refl _) (Nat.le_refl _)

theorem valid (mem : x ∈ g.solve menu xs) :
    Schedule menu xs x.tasks ∧ x.price = g.score x.tasks := by
  obtain ⟨ok,cost⟩ := (g.computed menu xs).1.valid _ mem
  rw [List.take_length] at ok
  exact ⟨ok,cost⟩

theorem covers {ts : List Task} (ok : Schedule menu xs ts) :
    ∃ x ∈ g.solve menu xs, g.le x.price (g.score ts) :=
  (g.computed menu xs).1.cover ts (by rw [List.take_length];exact ok)

theorem optimal {p : α} : p ∈ (g.solve menu xs).map Label.price ↔ g.Efficient menu xs p := by
  constructor
  · intro hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨ok,cost⟩ := g.valid mem
    refine ⟨⟨_,ok,cost.symm⟩,?_⟩
    rintro q ⟨ts,live,rfl⟩ le
    obtain ⟨y,hit,under⟩ := g.covers live
    have eq := g.unique (g.computed menu xs).2 hit mem (g.trans under le)
    subst y
    exact g.equal le under
  · rintro ⟨⟨ts,ok,rfl⟩,best⟩
    obtain ⟨x,mem,le⟩ := g.covers ok
    obtain ⟨live,cost⟩ := g.valid mem
    exact List.mem_map.mpr ⟨x,mem,best x.price ⟨_,live,cost.symm⟩ le⟩

end RCompress.LZ.Wave.Metric
