import RCompress.Spec.ScheduleJoin

namespace RCompress.Brotli.Encode.Optimal
open Cache

structure Pending where
  now : Live
  frames : List Frame

def Pending.start (r : Recent) : Pending := ⟨initial r,[]⟩
def Pending.add (p : Pending) (q : Phrase) : Pending :=
  ⟨fast p.now q,(p.now,q)::p.frames⟩

def Pending.represents (p : Pending) (r : Recent) (ps : List Phrase) :=
  p.now = (initial r).scan ps ∧ p.frames = prepare (initial r) [] ps

def Pending.resolve (p : Pending) (mode : Config) (f : Rates) :=
  get (p.frames.foldl (finish mode f) emptyRow) 7

def Pending.ready (p : Pending) := p.now.allowed == Cache.empty

variable {r t u : Recent} {v : Live} {p : Pending} {mode : Config} {fees : Rates}
  {as bs ps : List Phrase} {w : Nat}

theorem anchored (q : Phrase) (v : Live) (acc : List Frame) (ps : List Phrase) :
    prepare v acc (ps ++ [q]) = (v.scan ps,q)::prepare v acc ps := by
  induction ps generalizing v acc with
  | nil => rfl
  | cons head ps ih =>
    rw [List.cons_append,prepare,ih,prepare,fast_eq];rfl

theorem Pending.begin (r : Recent) : (Pending.start r).represents r [] := ⟨rfl,rfl⟩

theorem Pending.append (ok : p.represents r ps) (q : Phrase) :
    (p.add q).represents r (ps++[q]) := by
  obtain ⟨pos,seen⟩ := ok
  constructor
  · simp [Pending.add,Live.scan,fast_eq,List.foldl_append,pos]
  · simp only [Pending.add,seen,pos,anchored]

theorem Pending.best (width : legal w) (valid : ∀ q ∈ ps, Feasible w q)
    (stored : p.represents r ps) :
    Best mode fees r ps (p.resolve mode fees) := by
  rw [resolve,stored.2]
  exact optimal width valid mode fees r

theorem Pending.boundary (width : legal w) (valid : ∀ q ∈ ps, Feasible w q)
    (ok : p.represents r ps) (closed : p.ready) : Boundary mode r ps p.now.base := by
  have equal : p.now.allowed = Cache.empty := by
    have law : ∀ a : Fin 24, (shape a == Cache.empty) → shape a = Cache.empty := by decide +kernel
    simpa only [shape_rank] using law p.now.allowed.rank (by rwa [shape_rank])
  intro qs t path
  have endAt := (Cache.exact width valid mode (r := r) (t := t)).mpr ⟨_,path⟩
  rw [← ok.1] at endAt
  have same : p.now = initial p.now.base := by
    exact congrArg (Live.mk p.now.base) equal
  exact initial_only.mp (by rwa [← same])

theorem Boundary.join (x : Boundary mode r as t) (y : Boundary mode t bs u) :
    Boundary mode r (as++bs) u := by
  intro qs v sched
  obtain ⟨_,_,mid,_,first,last⟩ := sched.split
  rw [x _ _ first] at last
  exact y _ _ last

theorem Boundary.start (mode : Config) (r : Recent) : Boundary mode r [] r := by
  intro _ _ sched
  cases sched;rfl

end RCompress.Brotli.Encode.Optimal
