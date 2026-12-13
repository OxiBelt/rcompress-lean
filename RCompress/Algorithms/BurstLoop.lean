import RCompress.Algorithms.BurstHybrid

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

/-- Any equal-head items immediately preceding a non-run phrase. -/
structure Job where
  source : Live
  rev : List Item
  crossing : Phrase

structure Trace where
  revJobs : List Job
  last : Live
  trailing : List Item

def record (acc : List Job) (v : Live) (rev : List Item) : List Phrase → Trace
  | [] => ⟨acc,v,rev⟩
  | q::qs =>
    match repeated v.base.last q with
    | some a => record acc v (a::rev) qs
    | none => record (⟨v,rev,q⟩::acc) (fast (after v rev) q) [] qs

def job (k : Nat) (m : Config) (p : Rates) (later : Row) (z : Job) :=
  solveRun k m p z.source z.rev (fill m p (after z.source z.rev) z.crossing later)

def play (k : Nat) (m : Config) (p : Rates) (t : Trace) :=
  t.revJobs.foldl (job k m p) (solveRun k m p t.last t.trailing emptyRow)

def loop (k : Nat) (m : Config) (p : Rates) (v : Live) (rev : List Item) (ps : List Phrase) :=
  play k m p (record [] v rev ps)

theorem replay (k : Nat) (m : Config) (p : Rates) (v : Live) (rev : List Item) (ps : List Phrase)
    (acc : List Job) :
    play k m p (record acc v rev ps) = acc.foldl (job k m p) (solve k m p v rev ps) := by
  induction ps generalizing v rev acc with
  | nil => rfl
  | cons q ps ih =>
    rw [record,solve]
    cases repeated v.base.last q <;> exact ih ..

@[csimp] theorem stack : solve = loop := by
  funext k m p v rev ps
  exact (replay k m p v rev ps []).symm

/-- Fold directly over the buffered items in the order they are available. -/
def foldWith (make : Config → Rates → Recent → Pass)
    (m : Config) (p : Rates) (v : Live) (rev : List Item) (later : Row) : Row :=
  let f := make m p v.base
  let x := rev.foldl (advance m p (bill f)) constant
  Array.ofFn fun i : Slot =>
    if v.allowed.enabled i then applyTo f x later i else none

def backwardRun := foldWith memo

def buffered (k : Nat) (m : Config) (p : Rates) (v : Live) (rev : List Item) (later : Row) :=
  if rev.isEmpty then later
  else if useRun k rev then backwardRun m p v rev later
  else regular m p v (original v rev) later

@[csimp] theorem direct : solveRun = buffered := by
  funext k m p v rev later
  simp [solveRun,buffered,backwardRun,foldWith,transform,collect]

end RCompress.Brotli.Encode.Optimal.Burst
