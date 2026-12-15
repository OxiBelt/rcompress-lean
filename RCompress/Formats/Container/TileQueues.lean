import RCompress.Formats.Container.TileRestartPlan

namespace RCompress.Container.Tiles.Blocks.Restart.Queues
open Search

def tariff (c d : Nat) (marked : Bool) :=
  width d + (fixedWidth c - (shortWidth c + marked.toNat*delta c))

theorem price_eq {c : Nat} (ok : 4 ≤ c) (d : Nat) {x : Word} (pos : 0 < span x) :
    opening c d x = tariff c d (lead x) := by
  rw [opening,premium,rate_eq ok pos,tariff]

def Before (a b : Ticket) :=
  a.position < b.position ∧ a.value.bits ≤ b.value.bits

def Ordered (ts : List Ticket) := ts.Pairwise Before

def first (fallback : Ticket) : List Ticket → List Ticket → Ticket
  | [], [] => fallback
  | a::_, [] => a
  | [], b::_ => b
  | a::_, b::_ => winner a b

theorem head_low {t : Ticket} {ts : List Ticket} (ord : Ordered (t::ts)) :
    ∀ u ∈ t::ts, t.value.bits ≤ u.value.bits := by
  intro u hit
  rcases List.mem_cons.mp hit with rfl|mem
  · exact Nat.le_refl _
  · exact ((List.pairwise_cons.mp ord).1 _ mem).2

theorem first_low {as bs : List Ticket} (a : Ordered as) (b : Ordered bs)
    {t : Ticket} (mem : t ∈ as++bs) : Lowest (as++bs) (first t as bs) := by
  cases as with
  | nil =>
    cases bs with
    | nil => contradiction
    | cons y ys => exact ⟨List.mem_cons_self ..,head_low b⟩
  | cons x xs =>
    cases bs with
    | nil =>
      rw [List.append_nil]
      exact ⟨List.mem_cons_self ..,head_low a⟩
    | cons y ys =>
      have low := head_low a
      have high := head_low b
      constructor
      · rw [first,winner]
        split <;> simp
      · intro u hit
        rw [first,winner]
        rcases List.mem_append.mp hit with h|h
        · have := low u h
          split <;> omega
        · have := high u h
          split <;> omega

def add (d i : Nat) (kind : Bool) (new : Ticket) (ts : List Ticket) :=
  ts.filter (live d i) ++ (if new.marked = kind then [new] else [])

theorem member (d i : Nat) (kind : Bool) (new t : Ticket) (ts : List Ticket) :
    t ∈ add d i kind new ts ↔
      (t ∈ ts ∧ i < t.position+d) ∨ t = new ∧ new.marked = kind := by
  rw [add]
  split <;> simp_all [live]

end RCompress.Container.Tiles.Blocks.Restart.Queues

namespace RCompress.Container.Tiles.Blocks.Restart.Queues
open Search

def Priced (c d i : Nat) (value : Nat) (kind : Bool) (t : Ticket) :=
  t.marked = kind ∧ t.position < i ∧ i ≤ t.position+d ∧
    value ≤ t.value.bits ∧ t.value.bits ≤ value + tariff c d kind

structure Valid (c d i value : Nat) (kind : Bool) (ts : List Ticket) : Prop where
  order : Ordered ts
  bounds : ∀ t ∈ ts, Priced c d i value kind t

variable {c d i v : Nat} {kind : Bool} {ts : List Ticket} {new : Ticket}

theorem ordered (good : Valid c d i v kind ts) (pos : new.position = i)
    (price : new.value.bits = v + tariff c d new.marked) :
    Ordered (add d i kind new ts) := by
  rw [Ordered,add,List.pairwise_append]
  refine ⟨List.Pairwise.filter _ good.order,by split <;> simp,?_⟩
  intro x mem y hit
  obtain ⟨_,lt,_,_,upper⟩ := good.bounds _ (List.mem_filter.mp mem).1
  split at hit
  next same =>
    obtain rfl := List.mem_singleton.mp hit
    rw [same] at price
    unfold Before
    omega
  next => contradiction

theorem bounds (depth : 0 < d) (good : Valid c d i v kind ts) (pos : new.position = i)
    (price : new.value.bits = v + tariff c d new.marked) {t : Ticket}
    (hit : t ∈ add d i kind new ts) : Priced c d (i+1) v kind t := by
  rcases (member ..).mp hit with ⟨old,le⟩|⟨rfl,same⟩
  · obtain ⟨label,lo,_,a,b⟩ := good.bounds t old
    exact ⟨label,by omega,le,a,b⟩
  · rw [same] at price
    exact ⟨same,by omega,by omega,by omega,by omega⟩

theorem reprice {u : Nat} {t : Ticket} (ok : Priced c d i v kind t)
    (lo : v ≤ u) (hi : u ≤ t.value.bits) : Priced c d i u kind t := by
  obtain ⟨label,a,b,_,bound⟩ := ok
  exact ⟨label,a,b,hi,by omega⟩

theorem membership (d i : Nat) (new t : Ticket) (as bs : List Ticket) :
    t ∈ add d i false new as ++ add d i true new bs ↔
    t ∈ new :: (as++bs).filter (live d i) := by
  simp only [List.mem_append,member,List.mem_cons,List.mem_filter,live,decide_eq_true_eq]
  cases new.marked <;> simp <;> grind

end RCompress.Container.Tiles.Blocks.Restart.Queues

namespace RCompress.Container.Tiles.Blocks.Restart.Queues
open Search

structure State where
  size : Nat
  best : Choice
  low : List Ticket
  high : List Ticket
  deriving Repr, BEq

def start : State := ⟨0,Search.empty,[],[]⟩

def State.active (q : State) := q.low++q.high

structure Ready (c d : Nat) (xs : List Word) (q : State) : Prop where
  covered : Pool c d xs q.active
  size : q.size = xs.length
  optimal : Best c d xs q.best
  low : Valid c d q.size q.best.bits false q.low
  high : Valid c d q.size q.best.bits true q.high

def step (c d : Nat) (q : State) (x : Word) : State :=
  let new := openRun c d q.size x q.best
  let a := add d q.size false new q.low
  let b := add d q.size true new q.high
  ⟨q.size+1,(first new a b).value,a,b⟩

variable {c d : Nat} {xs : List Word} {q : State} {x : Word}

theorem initial (c d : Nat) : Ready c d [] start := by
  have base (b : Bool) : Valid c d 0 0 b [] := ⟨.nil,by simp⟩
  exact ⟨empty_pool ..,rfl,Search.initial ..,base false,base true⟩

theorem ready (cap : 4 ≤ c) (depth : 0 < d) (old : Ready c d xs q) (pos : 0 < span x) :
    Ready c d (xs++[x]) (step c d q x) := by
  let new := openRun c d q.size x q.best
  let a := add d q.size false new q.low
  let b := add d q.size true new q.high
  have price : new.value.bits = q.best.bits+tariff c d new.marked :=
    congrArg (q.best.bits+·) (price_eq cap d pos)
  have index : new.position = q.size := rfl
  have left : Ordered a := ordered old.low index price
  have right : Ordered b := ordered old.high index price
  have win := first_low left right
    ((membership d q.size new new q.low q.high).mpr (List.mem_cons_self ..))
  have pool : Pool c d (xs++[x]) (a++b) := by
    have all := Search.extend depth old.covered old.optimal x
    rw [← old.size] at all
    constructor
    · intro t h;exact all.real t ((membership ..).mp h)
    · intro pre y rest eq le
      obtain ⟨t,hit,idx⟩ := all.all pre y rest eq le
      exact ⟨t,(membership ..).mpr hit,idx⟩
  have le : q.best.bits ≤ (first new a b).value.bits := by
    rcases List.mem_append.mp win.1 with m|m
    · exact (bounds depth old.low index price m).2.2.2.1
    · exact (bounds depth old.high index price m).2.2.2.1
  refine ⟨pool,by simp [step,old.size],Search.optimal pool win,⟨left,?_⟩,⟨right,?_⟩⟩
  · intro t h;exact reprice (bounds depth old.low index price h) le
      (win.2 t (List.mem_append.mpr (.inl h)))
  · intro t h;exact reprice (bounds depth old.high index price h) le
      (win.2 t (List.mem_append.mpr (.inr h)))

end RCompress.Container.Tiles.Blocks.Restart.Queues

namespace RCompress.Container.Tiles.Blocks.Restart.Queues
open Search

variable {c d : Nat} {xs : List Word} {q : State}

theorem ranks {ts : List Ticket} (ordered : Ordered ts) :
    (ts.map Ticket.position).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h => Nat.ne_of_lt h.1) ordered)

theorem unique {t u : Ticket} (a : Eligible c d xs t) (b : Eligible c d xs u)
    (eq : t.position = u.position) : t.marked = u.marked := by
  obtain ⟨p,x,rs,first,left,_,_,rfl⟩ := a
  obtain ⟨r,y,ts,second,right,_,_,rfl⟩ := b
  have hit := List.append_inj_right (left.symm.trans right) eq
  rw [(List.cons.inj hit).1]
  rfl

theorem space (ok : Ready c d xs q) : q.active.length ≤ d := by
  have nd : (q.active.map Ticket.position).Nodup := by
    rw [State.active,List.map_append]
    refine List.nodup_append.mpr ⟨ranks ok.low.order,ranks ok.high.order,?_⟩
    intro a ma b mb
    obtain ⟨t,l,rfl⟩ := List.mem_map.mp ma
    obtain ⟨u,r,rfl⟩ := List.mem_map.mp mb
    intro eq
    have same := unique (ok.covered.real t (List.mem_append.mpr (.inl l)))
      (ok.covered.real u (List.mem_append.mpr (.inr r))) eq
    rw [(ok.low.bounds _ l).1,(ok.high.bounds _ r).1] at same
    contradiction
  have sub : q.active.map Ticket.position ⊆ List.range' (q.size-d) d := by
    intro j h
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp h
    refine List.mem_range'.mpr ⟨t.position-(q.size-d),?_,?_⟩ <;>
      rcases List.mem_append.mp mem with m|m
    all_goals first | (have ⟨_,a,b,_⟩ := ok.low.bounds _ m;omega)
                    | (have ⟨_,a,b,_⟩ := ok.high.bounds _ m;omega)
  simpa using nd.length_le_of_subset sub

theorem extend (cap : 4 ≤ c) (depth : 0 < d) (old : Ready c d xs q)
    {ys : List Word} (alive : ∀ y ∈ ys, 0 < span y) :
    Ready c d (xs++ys) (ys.foldl (step c d) q) := by
  induction ys generalizing q xs with
  | nil => simpa using old
  | cons y ys ih =>
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp alive
    simpa using ih (ready cap depth old pos) tail

def run (c d : Nat) (xs : List Word) := xs.foldl (step c d) start

theorem complete (cap : 4 ≤ c) (depth : 0 < d)
    (alive : ∀ y ∈ xs, 0 < span y) : Ready c d xs (run c d xs) :=
  extend cap depth (initial c d) alive

theorem price (cap : 4 ≤ c) (depth : 0 < d) (alive : ∀ y ∈ xs, 0 < span y) :
    (run c d xs).best.bits = (Search.run c d xs).choice.bits := by
  have a := (complete cap depth alive).optimal
  have b := Search.exact c depth xs
  exact Nat.le_antisymm (Nat.le_trans (a.least _ b.valid b.source) (Nat.le_of_eq b.amount))
    (Nat.le_trans (b.least _ a.valid a.source) (Nat.le_of_eq a.amount))

end RCompress.Container.Tiles.Blocks.Restart.Queues
