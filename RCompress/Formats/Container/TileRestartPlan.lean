import RCompress.Formats.Container.TileRestartOpt

namespace RCompress.Container.Tiles.Blocks.Restart.Search

structure Choice where
  bits : Nat
  starts : List Nat
  deriving Repr, BEq

def reconstruct (xs : List Word) : List Nat → Plan
  | [] => []
  | i::is => reconstruct (xs.take i) is ++ [xs.drop i]

structure Best (c d : Nat) (xs : List Word) (pick : Choice) : Prop where
  valid : Slices d (reconstruct xs pick.starts)
  source : (reconstruct xs pick.starts).flatten = xs
  amount : fees c d (reconstruct xs pick.starts) = pick.bits
  least : ∀ rs, Slices d rs → rs.flatten = xs → pick.bits ≤ fees c d rs

def empty : Choice := ⟨0,[]⟩

theorem initial (c d : Nat) : Best c d [] empty :=
  ⟨by intro _ h;contradiction,rfl,rfl,fun _ _ _ => Nat.zero_le _⟩

structure Ticket where
  position : Nat
  marked : Bool
  value : Choice
  deriving Repr, BEq

def openRun (c d i : Nat) (y : Word) (p : Choice) : Ticket :=
  ⟨i,lead y,⟨p.bits+opening c d y,i::p.starts⟩⟩

def Eligible (c d : Nat) (xs : List Word) (t : Ticket) :=
  ∃ pre y rest choice, xs = pre ++ y::rest ∧ rest.length < d ∧
    Best c d pre choice ∧ t = openRun c d pre.length y choice

def Complete (xs : List Word) (d : Nat) (ts : List Ticket) :=
  ∀ pre y rest, xs = pre ++ y::rest → rest.length < d →
    ∃ t ∈ ts, t.position = pre.length

structure Pool (c d : Nat) (xs : List Word) (ts : List Ticket) : Prop where
  real : ∀ t ∈ ts, Eligible c d xs t
  all : Complete xs d ts

def Lowest (ts : List Ticket) (t : Ticket) :=
  t ∈ ts ∧ ∀ u ∈ ts, t.value.bits ≤ u.value.bits

theorem last_price (c d : Nat) (rs : Plan) (x : Word) (xs : List Word) :
    fees c d (rs++[x::xs]) = fees c d rs + opening c d x := by
  induction rs with
  | nil => simp [fees]
  | cons r rs ih =>
    cases r <;> simp [fees,ih,Nat.add_assoc]

theorem split_end {α : Type} (xs : List α) :
    xs = [] ∨ ∃ pre x, xs = pre ++ [x] := by
  rcases List.eq_nil_or_concat xs with small|⟨pre,x,eq⟩
  · exact .inl small
  · exact .inr ⟨pre,x,by simpa using eq⟩

end RCompress.Container.Tiles.Blocks.Restart.Search

namespace RCompress.Container.Tiles.Blocks.Restart.Search

variable {c d : Nat} {xs : List Word} {ts : List Ticket} {t : Ticket}

theorem lower (pool : Pool c d xs ts) (win : Lowest ts t) (candidate : Plan)
    (ok : Slices d candidate) (same : candidate.flatten = xs) :
    t.value.bits ≤ fees c d candidate := by
  rcases split_end candidate with rfl|⟨rs,x,rfl⟩
  · obtain ⟨pre,y,z,_,eq,_⟩ := pool.real _ win.1
    simp [← same] at eq
  obtain ⟨valid,last⟩ := List.forall_mem_append.mp ok
  have endSize := last x (List.mem_singleton_self _)
  cases x with
  | nil => simp at endSize
  | cons u rest =>
    have eq : xs = rs.flatten ++ u::rest := by simpa using same.symm
    obtain ⟨v,mem,index⟩ := pool.all _ _ _ eq endSize.2
    obtain ⟨pre,b,after,choice,spell,_,best,rfl⟩ := pool.real v mem
    have split := List.append_inj (spell.symm.trans eq) index
    obtain ⟨rfl,rfl⟩ := List.cons.inj split.2
    rw [last_price]
    exact Nat.le_trans (win.2 _ mem) (Nat.add_le_add_right
      (best.least rs valid split.1.symm) _)

theorem optimal (pool : Pool c d xs ts) (win : Lowest ts t) : Best c d xs t.value := by
  have all := lower pool win
  obtain ⟨pre,x,rest,choice,rfl,le,old,rfl⟩ := pool.real t win.1
  let runs := reconstruct pre choice.starts
  have repr :
      reconstruct (pre++x::rest) (openRun c d pre.length x choice).value.starts =
        runs ++ [x::rest] := by
    simp only [openRun,reconstruct,List.take_left,List.drop_left]
    rfl
  refine ⟨?_,?_,?_,all⟩
  · rw [repr]
    exact List.forall_mem_append.mpr ⟨old.valid,
      List.forall_mem_singleton.mpr ⟨Nat.succ_pos _,le⟩⟩
  · rw [repr,List.flatten_append,show runs.flatten = pre from old.source]
    simp
  · rw [repr,last_price,show fees c d runs = choice.bits from old.amount]
    rfl

end RCompress.Container.Tiles.Blocks.Restart.Search

namespace RCompress.Container.Tiles.Blocks.Restart.Search

def live (d i : Nat) (t : Ticket) := decide (i < t.position+d)

def update (c d i : Nat) (x : Word) (best : Choice) (ts : List Ticket) :=
  openRun c d i x best :: ts.filter (live d i)

variable {c d : Nat} {xs : List Word} {ts : List Ticket} {p : Choice}

theorem keep (x : Word) {t : Ticket} (old : Eligible c d xs t)
    (yes : live d xs.length t) : Eligible c d (xs++[x]) t := by
  obtain ⟨pre,g,rest,q,rfl,_,ready,rfl⟩ := old
  refine ⟨pre,g,rest++[x],q,by simp,?_,ready,rfl⟩
  simp only [live,decide_eq_true_eq,openRun,List.length_append,List.length_cons,
    List.length_nil] at yes ⊢
  omega

theorem extend (depth : 0 < d) (pool : Pool c d xs ts) (best : Best c d xs p) (x : Word) :
    Pool c d (xs++[x]) (update c d xs.length x p ts) := by
  constructor
  · intro t mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨xs,x,[],p,rfl,depth,best,rfl⟩
    · obtain ⟨old,yes⟩ := List.mem_filter.mp hit
      exact keep x (pool.real _ old) yes
  · intro pre g rest same lo
    rcases split_end rest with rfl|⟨ys,y,rfl⟩
    · have len := congrArg List.length same
      simp at len
      exact ⟨_,List.mem_cons_self ..,len⟩
    · have hit : xs++[x] = (pre++g::ys) ++ [y] := by simpa [List.append_assoc] using same
      have length : xs.length = (pre++g::ys).length := by
        have e := congrArg List.length hit
        rw [List.length_append (as := xs),List.length_append (as := pre++g::ys)] at e
        exact Nat.add_right_cancel e
      have eq := List.append_inj_left hit length
      obtain ⟨u,member,index⟩ := pool.all pre g ys eq (by simp at lo;omega)
      refine ⟨u,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨member,?_⟩),index⟩
      simp only [live,decide_eq_true_eq,index,length,List.length_append,List.length_cons,
        List.length_nil] at lo ⊢
      omega

theorem empty_pool (c d : Nat) : Pool c d [] [] := by
  refine ⟨by simp,?_⟩
  intro pre x rest eq
  simp at eq

def winner (a b : Ticket) := if b.value.bits < a.value.bits then b else a

theorem best (t : Ticket) (ts : List Ticket) :
    Lowest (t::ts) (ts.foldl winner t) := by
  induction ts generalizing t with
  | nil => simp [Lowest]
  | cons u us ih =>
    obtain ⟨hit,low⟩ := ih (winner t u)
    have le := low (winner t u) (List.mem_cons_self ..)
    rw [List.foldl_cons]
    constructor
    · rcases List.mem_cons.mp hit with equal|late
      · rw [equal,winner];split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ late)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · unfold winner at le ⊢;split at le <;> split <;> omega
      rcases List.mem_cons.mp h with rfl|h
      · unfold winner at le ⊢;split at le <;> split <;> omega
      exact low _ (List.mem_cons_of_mem _ h)

end RCompress.Container.Tiles.Blocks.Restart.Search

namespace RCompress.Container.Tiles.Blocks.Restart.Search

structure Table where
  used : Nat
  candidates : List Ticket
  choice : Choice
  deriving Repr, BEq

def start : Table := ⟨0,[],empty⟩

def push (c d : Nat) (q : Table) (x : Word) :=
  let new := openRun c d q.used x q.choice
  let rest := q.candidates.filter (live d q.used)
  Table.mk (q.used+1) (new::rest) (rest.foldl winner new).value

structure Ready (c d : Nat) (xs : List Word) (q : Table) : Prop where
  size : q.used = xs.length
  pool : Pool c d xs q.candidates
  optimal : Best c d xs q.choice

variable {c d : Nat} {q : Table} {xs : List Word}

theorem advance (depth : 0 < d) (ok : Ready c d xs q) (x : Word) :
    Ready c d (xs++[x]) (push c d q x) := by
  have h := extend depth ok.pool ok.optimal x
  rw [← ok.size] at h
  exact ⟨by simp [push,ok.size],h,optimal h (best ..)⟩

theorem resume (depth : 0 < d) (ok : Ready c d xs q) (ys : List Word) :
    Ready c d (xs++ys) (ys.foldl (push c d) q) := by
  induction ys generalizing q xs with
  | nil => simpa using ok
  | cons y ys ih =>
    rw [List.foldl_cons]
    simpa using ih (advance depth ok y)

def run (c d : Nat) (xs : List Word) := xs.foldl (push c d) start
def plan (c d : Nat) (xs : List Word) := reconstruct xs (run c d xs).choice.starts

theorem exact (c : Nat) (depth : 0 < d) (xs : List Word) :
    Best c d xs (run c d xs).choice :=
  (resume depth (show Ready c d [] start from ⟨rfl,empty_pool ..,initial ..⟩) xs).optimal

theorem wire_minimum (ok : 4 ≤ c) (depth : 0 < d) (valid : Valid (previous c) c xs) :
    let rs := plan c d xs
    Legal c d rs ∧ rs.flatten = xs ∧
      ∀ other, Slices d other → other.flatten = xs →
        (wire c d rs).length ≤ (wire c d other).length := by
  have h := exact c depth xs
  refine ⟨permit ok (by rw [plan,h.source];exact valid) h.valid,h.source,?_⟩
  intro other small same
  rw [plan,Restart.compare ok h.valid small (h.source.trans same.symm),h.amount]
  exact h.least _ small same

end RCompress.Container.Tiles.Blocks.Restart.Search
