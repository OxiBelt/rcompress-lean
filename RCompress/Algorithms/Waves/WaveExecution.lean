import RCompress.Algorithms.Waves.WaveSeparation

namespace RCompress.LZ.Wave

/-- A width and a bound on synchronized table substitutions. -/
structure Mode where
  width : Nat
  stages : Nat
  deriving Repr, DecidableEq, Inhabited

structure Task where
  mode : Mode
  lanes : Nat
  deriving Repr, DecidableEq, Inhabited

def Allows (m : Mode) (xs : List Op) :=
  0 < xs.length ∧ xs.length ≤ m.width ∧ Resolved xs (2^m.stages)

/-- Independent ordered partitions. Cuts may occur inside a copy.
    Each nonempty piece must be covered by one advertised mode. -/
inductive Schedule (menu : List Mode) : List Op → List Task → Prop where
  | nil : Schedule menu [] []
  | issue {xs ys m rest} : m ∈ menu → Allows m xs → Schedule menu ys rest →
      Schedule menu (xs++ys) (⟨m,xs.length⟩::rest)

def perform (menu : List Mode) (h : Bytes) (xs : List Op) : List Task → Option Bytes
  | [] => if xs.isEmpty then some [] else none
  | a::rest => do
    guard (a.mode ∈ menu ∧ 0 < a.lanes ∧ a.lanes ≤ a.mode.width ∧ a.lanes ≤ xs.length)
    let out ← materialize h (xs.take a.lanes) a.mode.stages
    let after ← perform menu (h++out) (xs.drop a.lanes) rest
    return out++after

variable {menu : List Mode} {xs ys : List Op} {tasks : List Task} {a : Task} {h v : Bytes}

theorem split (run : execute h (xs++ys) = some v) :
    ∃ u w, execute h xs = some u ∧ execute (h++u) ys = some w ∧ v = u++w := by
  rw [append] at run
  obtain ⟨u,first,later⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨w,last,done⟩ := Option.bind_eq_some_iff.mp later
  cases done
  exact ⟨u,w,first,last,rfl⟩

theorem tail (run : execute h xs = some v) (n : Nat) :
    ∃ u w, execute h (xs.take n) = some u ∧ execute (h++u) (xs.drop n) = some w ∧
      v = u++w := split (by rw [List.take_append_drop];exact run)

theorem Schedule.count (ok : Schedule menu xs tasks) :
    (tasks.map Task.lanes).sum = xs.length ∧ tasks.length ≤ xs.length := by
  induction ok with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | issue _ live _ ih =>
    have := live.1
    rw [List.map_cons,List.sum_cons,List.length_append,List.length_cons]
    dsimp only;omega

theorem Schedule.execute (ok : Schedule menu xs tasks) (run : Wave.execute h xs = some v) :
    perform menu h xs tasks = some v := by
  induction ok generalizing h v with
  | nil => cases run;rfl
  | @issue x y m rest available allow _ ih =>
    obtain ⟨u,w,start,finish,rfl⟩ := split run
    have ⟨positive,fit,ready⟩ := allow
    have active := (finished start m.stages).mpr ready
    simp [perform,guard,available,positive,fit,active,ih finish]

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {menu : List Mode} {xs : List Op} {tasks : List Task} {h v out : Bytes}

theorem legalPlan (run : execute h xs = some v)
    (hit : perform menu h xs tasks = some out) : Schedule menu xs tasks := by
  induction tasks generalizing h v xs out with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons => contradiction
  | cons a tasks ih =>
    rw [perform,guard] at hit
    split at hit
    next yes =>
      obtain ⟨avail,pos,le,bound⟩ := yes
      obtain ⟨u,w,start,finish,rfl⟩ := tail run a.lanes
      rw [materialized start] at hit
      split at hit
      next all =>
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨_,e,later⟩ := Option.bind_eq_some_iff.mp rest
        cases e
        obtain ⟨_,more,_⟩ := Option.bind_eq_some_iff.mp later
        have len : (xs.take a.lanes).length = a.lanes := by
          rw [List.length_take,Nat.min_eq_left bound]
        have valid : Allows a.mode (xs.take a.lanes) :=
          ⟨by omega,by omega,(exact_iff ..).mp all⟩
        have part := Schedule.issue avail valid (ih finish more)
        rw [len,List.take_append_drop] at part
        exact part
      next => contradiction
    next => contradiction

theorem correct (run : execute h xs = some v) :
    perform menu h xs tasks = some out ↔ Schedule menu xs tasks ∧ out = v := by
  constructor
  · intro hit
    have valid := legalPlan run hit
    exact ⟨valid,Option.some.inj (hit.symm.trans (valid.execute run))⟩
  · rintro ⟨ok,rfl⟩;exact ok.execute run

def read (menu : List Mode) (p : Limits) (h : Bytes) (k : Nat) (ts : List Token)
    (tasks : List Task) : Option Bytes :=
  if check p h.length k ts then perform menu h (program ts) tasks else none

theorem acceptance {p : Limits} {k : Nat} {ts : List Token} :
    read menu p h k ts tasks = some v ↔
      Expands p h ts v ∧ v.length ≤ k ∧ Schedule menu (program ts) tasks := by
  constructor
  · rw [read]
    split
    next ok =>
      obtain ⟨u,run,cap⟩ := complete ok
      rw [correct (accurate run)]
      rintro ⟨good,rfl⟩
      exact ⟨run,cap,good⟩
    next => intro h;contradiction
  · rintro ⟨run,cap,schedule⟩
    rw [read,ite_eq_left (enough run cap)]
    exact schedule.execute (accurate run)

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

variable {menu : List Mode} {xs : List Op} {tasks : List Task} {h v : Bytes}
    {w r : Nat} {ks : List Nat} {p : Limits} {k : Nat} {ts : List Token}

theorem planOf (available : Mode.mk w r ∈ menu) (fit : w ≤ 2^r)
    (run : execute h xs = some v) (valid : Plan w xs.length ks) :
    Schedule menu xs (ks.map fun n => ⟨⟨w,r⟩,n⟩) := by
  induction ks generalizing xs h v with
  | nil =>
    have eq := List.eq_nil_of_length_eq_zero valid.1.symm
    rw [eq];exact .nil
  | cons k ks ih =>
    obtain ⟨sum,room⟩ := valid
    obtain ⟨⟨pos,small⟩,more⟩ := List.forall_mem_cons.mp room
    rw [List.sum_cons] at sum
    have len : (xs.take k).length = k := by rw [List.length_take];omega
    obtain ⟨u,z,start,finish,rfl⟩ := tail run k
    have rest := ih finish ⟨by rw [List.length_drop];omega,more⟩
    have allow : Allows ⟨w,r⟩ (xs.take k) :=
      ⟨by omega,show (xs.take k).length ≤ w by omega,(finished start r).mp (full start (by omega))⟩
    have whole := Schedule.issue available allow rest
    rw [List.take_append_drop,len] at whole
    exact whole

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

def uniformPlan (m : Mode) (n : Nat) :=
  (schedule m.width n).map fun k => Task.mk m k

theorem fixed {menu : List Mode} {m : Mode} (yes : m ∈ menu)
    (pos : 0 < m.width) (fit : m.width ≤ 2^m.stages)
    (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    read menu p h k ts (uniformPlan m (program ts).length) = scalarRead p h k ts := by
  apply Option.ext
  intro v
  rw [acceptance,accepted]
  refine ⟨fun ⟨ok,cap,_⟩ => ⟨ok,cap⟩,?_⟩
  rintro ⟨ok,cap⟩
  exact ⟨ok,cap,planOf yes fit (accurate ok) (schedule_valid pos _)⟩

theorem tasksMin {w : Nat} (pos : 0 < w) {menu : List Mode} {xs : List Op} {ts : List Task}
    (cap : ∀ m ∈ menu, m.width ≤ w) (ok : Schedule menu xs ts) :
    rounds w xs.length ≤ ts.length := by
  rw [rounds_le pos]
  induction ok with
  | nil => exact Nat.zero_le _
  | @issue x y m rest yes valid _ ih =>
    have := Nat.le_trans valid.2.1 (cap m yes)
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem taskCount {m : Mode} (pos : 0 < m.width) (n : Nat) :
    (uniformPlan m n).length = rounds m.width n := by
  rw [uniformPlan,List.length_map,schedule_length pos]

end RCompress.LZ.Wave
