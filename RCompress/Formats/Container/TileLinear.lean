import RCompress.Formats.Container.TileQueues

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo
open Search

structure Side where
  head : List Ticket
  rev : List Ticket
  deriving BEq, Repr

namespace Side

def list (q : Side) := q.head++q.rev.reverse
def Stable (q : Side) := q.head = [] → q.rev = []

def make (h r : List Ticket) : Side :=
  match h with
  | [] => ⟨r.reverse,[]⟩
  | _::_ => ⟨h,r⟩

theorem list_make (h r : List Ticket) : (make h r).list = h++r.reverse := by
  cases h <;> simp [make,list]

theorem made (h r : List Ticket) : (make h r).Stable := by
  cases h <;> simp [make,Stable]

def trim (d i : Nat) (q : Side) : Side :=
  match q.head with
  | [] => q
  | t::ts => if live d i t then q else make ts q.rev

def insert (q : Side) (t : Ticket) := make q.head (t::q.rev)

theorem trimmed {q : Side} (stable : q.Stable) (d i : Nat) : (trim d i q).Stable := by
  rw [trim]
  split
  · exact stable
  · split
    · exact stable
    · exact made _ _

theorem list_insert (q : Side) (t : Ticket) :
    (insert q t).list = q.list ++ [t] := by
  rw [insert,list_make,list,List.reverse_cons,List.append_assoc]

end Side
end RCompress.Container.Tiles.Blocks.Restart.Fifo

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo.Side
open Search

variable {c d i v : Nat} {label : Bool} {q : Side}

theorem remaining {t : Ticket} {ts : List Ticket}
    (ok : Queues.Valid c d i v label (t::ts)) : ts.filter (live d i) = ts := by
  apply List.filter_eq_self.mpr
  intro u mem
  have rank := ((List.pairwise_cons.mp ok.order).1 u mem).1
  have ⟨_,_,seen,_⟩ := ok.bounds t (List.mem_cons_self ..)
  exact decide_eq_true (by omega)

theorem list_trim (stable : q.Stable) (ok : Queues.Valid c d i v label q.list) :
    (q.trim d i).list = q.list.filter (live d i) := by
  cases h : q.head with
  | nil => simp [trim,list,h,stable h]
  | cons t ts =>
    rw [list,h,List.cons_append] at ok
    have kept := remaining ok
    cases hit : live d i t <;>
      simp only [trim,h,hit,Bool.false_eq_true,↓reduceIte,list_make] <;>
      simp [list,h,hit,kept]

def update (d i : Nat) (kind : Bool) (new : Ticket) (q : Side) : Side :=
  let kept := trim d i q
  if new.marked = kind then kept.insert new else kept

theorem stable_update (stable : q.Stable) (d i : Nat) (kind : Bool) (new : Ticket) :
    (update d i kind new q).Stable := by
  unfold update
  split
  · exact made _ _
  · exact trimmed stable d i

theorem list_update (stable : q.Stable) (ok : Queues.Valid c d i v label q.list)
    (new : Ticket) : (update d i label new q).list = Queues.add d i label new q.list := by
  unfold update Queues.add
  split
  · rw [list_insert,list_trim stable ok]
  · rw [List.append_nil,list_trim stable ok]

end RCompress.Container.Tiles.Blocks.Restart.Fifo.Side

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo
open Search

theorem first {x y : Side} (a : x.Stable) (b : y.Stable) (fallback : Ticket) :
    Queues.first fallback x.head y.head = Queues.first fallback x.list y.list := by
  have left (s : Side) (ok : s.Stable) (empty : s.head = []) : s.list = [] := by
    simp [Side.list,empty,ok empty]
  cases hx : x.head with
  | nil =>
    rw [left x a hx]
    cases hy : y.head with
    | nil => rw [left y b hy]
    | cons => simp [Side.list,hy,Queues.first]
  | cons =>
    cases hy : y.head with
    | nil => rw [left y b hy];simp [Side.list,hx,Queues.first]
    | cons => simp [Side.list,hx,hy,Queues.first]

structure State where
  size : Nat
  best : Choice
  low : Side
  high : Side
  deriving Repr, BEq

def start : State := ⟨0,Search.empty,⟨[],[]⟩,⟨[],[]⟩⟩

def view (q : State) : Queues.State := ⟨q.size,q.best,q.low.list,q.high.list⟩

def step (c d : Nat) (q : State) (g : Word) :=
  let new := openRun c d q.size g q.best
  let a := q.low.update d q.size false new
  let b := q.high.update d q.size true new
  State.mk (q.size+1) (Queues.first new a.head b.head).value a b

def Ready (c d : Nat) (xs : List Word) (q : State) :=
  q.low.Stable ∧ q.high.Stable ∧ Queues.Ready c d xs (view q)

variable {c d : Nat} {q : State} {xs : List Word}

theorem initial (c d : Nat) : Ready c d [] start :=
  ⟨fun _ => rfl,fun _ => rfl,Queues.initial ..⟩

theorem refine_step (ok : Ready c d xs q) (g : Word) :
    view (step c d q g) = Queues.step c d (view q) g := by
  let new := openRun c d q.size g q.best
  have left := Side.stable_update ok.1 d q.size false new
  have right := Side.stable_update ok.2.1 d q.size true new
  have a := Side.list_update ok.1 ok.2.2.low new
  have b := Side.list_update ok.2.1 ok.2.2.high new
  simp only [view] at a b
  simp only [new] at a b left right
  simp only [view,step,Queues.step,first left right,a,b]

theorem advance (cap : 4 ≤ c) (depth : 0 < d) (ok : Ready c d xs q)
    {g : Word} (pos : 0 < span g) : Ready c d (xs++[g]) (step c d q g) := by
  refine ⟨Side.stable_update ok.1 _ _ _ _,Side.stable_update ok.2.1 _ _ _ _,?_⟩
  rw [refine_step ok]
  exact Queues.ready cap depth ok.2.2 pos

end RCompress.Container.Tiles.Blocks.Restart.Fifo

namespace RCompress.Container.Tiles.Blocks.Restart.Fifo
open Search

variable {c d : Nat} {q : State} {xs ys : List Word}

theorem walk (cap : 4 ≤ c) (depth : 0 < d) (ok : Ready c d xs q)
    (live : ∀ g ∈ ys, 0 < span g) :
    view (ys.foldl (step c d) q) = ys.foldl (Queues.step c d) (view q) := by
  induction ys generalizing xs q with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp live
    rw [List.foldl_cons,List.foldl_cons,ih (advance cap depth ok first) more,refine_step ok]

def run (c d : Nat) (xs : List Word) := xs.foldl (step c d) start
def plan (c d : Nat) (xs : List Word) := reconstruct xs (run c d xs).best.starts

theorem same (cap : 4 ≤ c) (depth : 0 < d) (live : ∀ g ∈ xs, 0 < span g) :
    view (run c d xs) = Queues.run c d xs := walk cap depth (initial ..) live

theorem best (cap : 4 ≤ c) (depth : 0 < d) (live : ∀ g ∈ xs, 0 < span g) :
    Best c d xs (run c d xs).best := by
  have h := Queues.complete cap depth live
  rw [← same cap depth live] at h
  exact h.optimal

theorem wire_minimum (cap : 4 ≤ c) (depth : 0 < d) (valid : Valid (previous c) c xs) :
    let rs := plan c d xs
    Legal c d rs ∧ rs.flatten = xs ∧
      ∀ other, Slices d other → other.flatten = xs →
        (wire c d rs).length ≤ (wire c d other).length := by
  have live := allowed.mp (fixed_of_previous cap valid)
  have h := best cap depth (fun g mem => (live g mem).1)
  refine ⟨permit cap (by rw [plan,h.source];exact valid) h.valid,h.source,?_⟩
  intro other small same
  rw [plan,Restart.compare cap h.valid small (h.source.trans same.symm),h.amount]
  exact h.least _ small same

end RCompress.Container.Tiles.Blocks.Restart.Fifo
