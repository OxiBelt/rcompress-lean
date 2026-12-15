import RCompress.Algorithms.Waves.WavePrefix

namespace RCompress.LZ.Wave.DP

/-- Reversed schedules share tails. The stored price avoids a bill
    traversal inside each comparison. -/
structure Path where
  cost : Nat
  rev : List Task
  deriving Repr, DecidableEq

def Path.tasks (p : Path) := p.rev.reverse
def first : Path := ⟨0,[]⟩

def extend (f : Fee) (m : Mode) (k : Nat) (p : Path) : Path :=
  ⟨p.cost+f m,⟨m,k⟩::p.rev⟩

abbrev Lookup := Nat → Option Path

def trial (f : Fee) (e : Nat) (get : Lookup) (m : Mode) (i : Nat) : Option Path :=
  if i < e then (get i).map (extend f m (e-i)) else none

def choose (pool : List Path) : Option Path :=
  if h : pool = [] then none else some (pool.minOn Path.cost h)

def update (menu : List Mode) (f : Fee) (xs : List Op) (e : Nat) (get : Lookup) :=
  choose (menu.filterMap fun m => trial f e get m (earliest xs m e))

structure Legal (menu : List Mode) (f : Fee) (xs : List Op) (e : Nat) (p : Path) : Prop where
  live : Schedule menu (xs.take e) p.tasks
  sum : p.cost = bill f p.tasks

structure Cert (menu : List Mode) (f : Fee) (xs : List Op) (e : Nat) (v : Option Path) : Prop where
  valid : ∀ p, v = some p → Legal menu f xs e p
  covers : ∀ ts, Schedule menu (xs.take e) ts → ∃ p, v = some p ∧ p.cost ≤ bill f ts

variable {menu : List Mode} {f : Fee} {xs : List Op} {i e : Nat} {m : Mode}
    {pool : List Path} {p q : Path} {get : Lookup}

theorem member (h : choose pool = some p) : p ∈ pool := by
  rw [choose] at h
  split at h
  · contradiction
  · cases h;exact List.minOn_mem

theorem lower (mem : p ∈ pool) : ∃ q, choose pool = some q ∧ q.cost ≤ p.cost := by
  have ne := List.ne_nil_of_mem mem
  exact ⟨_,dite_eq_right ne,List.apply_minOn_le_of_mem mem⟩

theorem base (menu : List Mode) (f : Fee) (xs : List Op) : Cert menu f xs 0 (some first) :=
  ⟨fun _ eq => by cases eq;exact ⟨.nil,rfl⟩,
   fun _ _ => ⟨_,rfl,Nat.zero_le _⟩⟩

theorem advance (endAt : e ≤ xs.length) (past : ∀ j, j < e → Cert menu f xs j (get j))
    (yes : m ∈ menu) (ok : trial f e get m (earliest xs m e) = some p) :
    Legal menu f xs e p := by
  rw [trial] at ok
  split at ok
  next short =>
    obtain ⟨q,read,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨valid,sum⟩ := (past _ short).valid q read
    have eq : (extend f m (e-earliest xs m e) q).tasks =
        q.tasks++[⟨m,e-earliest xs m e⟩] := List.reverse_cons
    refine ⟨by rw [eq];exact finishAt valid yes endAt (Nat.le_refl _) short,?_⟩
    rw [eq,appended,extend,sum]
    rfl
  next => contradiction

theorem step (pos : 0 < e) (endAt : e ≤ xs.length)
    (past : ∀ j, j < e → Cert menu f xs j (get j)) :
    Cert menu f xs e (update menu f xs e get) := by
  constructor
  · intro p found
    obtain ⟨m,yes,trial⟩ := List.mem_filterMap.mp (member found)
    exact advance endAt past yes trial
  · intro ts valid
    obtain ⟨m,yes,pre,lt,ok,_,price⟩ := relocate valid pos endAt
    obtain ⟨q,read,cheap⟩ := (past _ lt).covers pre ok
    let path := extend f m (e-earliest xs m e) q
    have attainable : trial f e get m (earliest xs m e) = some path := by
      rw [trial,ite_eq_left lt,read];rfl
    obtain ⟨w,found,bound⟩ := lower (List.mem_filterMap.mpr ⟨m,yes,attainable⟩ :
      path ∈ menu.filterMap fun m => trial f e get m (earliest xs m e))
    exact ⟨w,found,Nat.le_trans bound (Nat.le_trans (Nat.add_le_add_right cheap (f m)) (price f))⟩

end RCompress.LZ.Wave.DP

namespace RCompress.LZ.Wave.DP

abbrev Table := Array (Option Path)

def readAt (q : Table) (e : Nat) := q[e]?.getD none

def table (menu : List Mode) (f : Fee) (xs : List Op) : Nat → Table
  | 0 => #[some first]
  | i+1 =>
    let old := table menu f xs i
    old.push (update menu f xs (i+1) (readAt old))

def solve (menu : List Mode) (f : Fee) (xs : List Op) :=
  readAt (table menu f xs xs.length) xs.length

variable {menu : List Mode} {f : Fee} {xs : List Op} {i e : Nat} {m : Mode}

theorem size (menu : List Mode) (f : Fee) (xs : List Op) (i : Nat) :
    (table menu f xs i).size = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [table,Array.size_push,ih]

theorem certified (menu : List Mode) (f : Fee) (endAt : e ≤ xs.length) (le : i ≤ e) :
    Cert menu f xs i (readAt (table menu f xs e) i) := by
  induction e generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact base _ _ _
  | succ e ih =>
    rw [readAt,table,Array.getElem?_push,size]
    split
    next eq =>
      subst i
      exact step (Nat.succ_pos _) endAt (fun j lt => ih (by omega) (by omega))
    next => exact ih (by omega) (by omega)

theorem optimal (menu : List Mode) (f : Fee) (xs : List Op) :
    Cert menu f xs xs.length (solve menu f xs) :=
  certified _ _ (Nat.le_refl _) (Nat.le_refl _)

theorem solved {p : Path} (hit : solve menu f xs = some p) :
    Best menu f xs p.tasks ∧ p.cost = bill f p.tasks := by
  have cert := optimal menu f xs
  obtain ⟨valid,sum⟩ := cert.valid p hit
  rw [List.take_length] at valid
  refine ⟨⟨valid,?_⟩,sum⟩
  intro ts ok
  obtain ⟨q,found,le⟩ := cert.covers ts (by rw [List.take_length];exact ok)
  rw [hit] at found
  cases found
  rwa [← sum]

theorem impossible : solve menu f xs = none ↔ ∀ ts, ¬Schedule menu xs ts := by
  constructor
  · intro no ts ok
    obtain ⟨q,found,_⟩ := (optimal menu f xs).covers ts (by rw [List.take_length];exact ok)
    rw [no] at found;contradiction
  · intro no
    cases h : solve menu f xs with
    | none => rfl
    | some p => exact (no _ (solved h).1.1).elim

theorem agrees (menu : List Mode) (f : Fee) (xs : List Op) :
    (solve menu f xs).map Path.cost = (oracle menu f xs).map (bill f) := by
  have result := solvedByOracle menu f xs
  cases ans : oracle menu f xs with
  | none =>
    rw [ans] at result
    rw [impossible.mpr result];rfl
  | some ts =>
    rw [ans] at result
    change Best menu f xs ts at result
    cases hit : solve menu f xs with
    | none => exact (impossible.mp hit _ result.1).elim
    | some q =>
      have ⟨best,sum⟩ := solved hit
      rw [Option.map_some,Option.map_some,sum]
      exact congrArg some (Nat.le_antisymm (best.2 _ result.1) (result.2 _ best.1))

end RCompress.LZ.Wave.DP

namespace RCompress.LZ.Wave.DP

variable {menu : List Mode} {xs : List Op} {h v : Bytes} {m : Mode} {f : Fee}

theorem feasible (run : execute h xs = some v) (yes : m ∈ menu) (wide : 0 < m.width)
    {i : Nat} (endAt : i ≤ xs.length) : ∃ ts, Schedule menu (xs.take i) ts := by
  induction i with
  | zero => exact ⟨[],.nil⟩
  | succ i ih =>
    have h := prior run wide (Nat.succ_pos _) endAt
    obtain ⟨ts,head⟩ := ih (by omega)
    exact ⟨_,finishAt head yes endAt (Nat.le_of_lt_succ h) (Nat.lt_succ_self _)⟩

theorem realize (run : execute h xs = some v) (yes : m ∈ menu) (wide : 0 < m.width)
    (f : Fee) :
    ∃ p, solve menu f xs = some p ∧ Best menu f xs p.tasks ∧
      perform menu h xs p.tasks = some v := by
  obtain ⟨ts,head⟩ := feasible run yes wide (Nat.le_refl _)
  obtain ⟨p,ok,_⟩ := (optimal menu f xs).covers _ head
  exact ⟨_,ok,(solved ok).1,(solved ok).1.1.execute run⟩

def replay (menu : List Mode) (f : Fee) (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    Option Bytes :=
  if check p h.length k ts then
    let xs := program ts
    (solve menu f xs).bind fun path => perform menu h xs path.tasks
  else none

theorem decode (yes : m ∈ menu) (wide : 0 < m.width) (p : Limits) (h : Bytes)
    (k : Nat) (ts : List Token) (f : Fee) :
    replay menu f p h k ts = scalarRead p h k ts := by
  rw [replay,scalarRead]
  split
  next ok =>
    obtain ⟨v,run,_⟩ := complete ok
    obtain ⟨path,hit,_,agree⟩ := realize (accurate run) yes wide f
    simp only [hit,Option.bind_some,agree,accurate run]
  next => rfl

theorem monotone {i j : Nat} {a b : Path} (le : i ≤ j)
    (earlier : Cert menu f xs i (some a)) (later : Cert menu f xs j (some b)) :
    a.cost ≤ b.cost := by
  obtain ⟨valid,sum⟩ := later.valid _ rfl
  obtain ⟨us,ok,h⟩ := shrink valid le
  obtain ⟨p,price,low⟩ := earlier.covers us ok
  cases price
  rw [sum]
  exact Nat.le_trans low (h _)

end RCompress.LZ.Wave.DP
