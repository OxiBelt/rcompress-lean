import RCompress.Algorithms.RecentStep

namespace RCompress.Brotli.Encode.Optimal
open Cache

def emptyRow : Row := Array.replicate 8 (some start)

def fill (mode : Config) (p : Rates) (v : Live) (part : Phrase) (a : Row) : Row :=
  Array.ofFn fun i : Slot => if v.allowed.enabled i then step mode p v part a i else none

def build (mode : Config) (p : Rates) (v : Live) : List Phrase → Row
  | [] => emptyRow
  | q::ps => fill mode p v q (build mode p (fast v q) ps)

abbrev Frame := Live × Phrase

def prepare (v : Live) (rev : List Frame) : List Phrase → List Frame
  | [] => rev
  | q::ps => prepare (fast v q) ((v,q)::rev) ps

def finish (mode : Config) (p : Rates) (a : Row) (pair : Frame) :=
  fill mode p pair.1 pair.2 a

def schedule (mode : Config) (p : Rates) (v : Live) (ps : List Phrase) :=
  (prepare v [] ps).foldl (finish mode p) emptyRow

def run (mode : Config) (p : Rates) (r : Recent) (ps : List Phrase) :=
  get (schedule mode p (initial r) ps) 7

variable {mode : Config} {p : Rates} {v : Live} {part : Phrase} {ps : List Phrase}
  {a : Row} {i : Slot} {w : Nat} {x : Answer}

theorem seed (mode : Config) (p : Rates) (v : Live) : Correct mode p v [] emptyRow := by
  intro i _
  have le := i.isLt
  simp only [get,emptyRow,Array.getElem?_replicate,le,↓reduceIte,Option.join_some]
  exact empty ..

theorem sound (width : legal w) (valid : ∀ q ∈ ps, Feasible w q) (mode : Config) (p : Rates) (v : Live) :
    Correct mode p v ps (build mode p v ps) := by
  induction ps generalizing v with
  | nil => exact seed mode p v
  | cons q ps ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    intro i live
    rw [build]
    have here (row : Row) : get (fill mode p v q row) i = step mode p v q row i := by
      simp [get,fill,i.isLt,live]
    rw [here]
    exact step_ok width first live (ih rest _)

theorem order (mode : Config) (p : Rates) (v : Live) (rev : List Frame) (ps : List Phrase) :
    (prepare v rev ps).foldl (finish mode p) emptyRow =
      rev.foldl (finish mode p) (build mode p v ps) := by
  induction ps generalizing v rev with
  | nil => rfl
  | cons q ps ih =>
    rw [prepare,ih,List.foldl_cons];rfl

theorem optimal (width : legal w) (valid : ∀ q ∈ ps, Feasible w q)
    (mode : Config) (p : Rates) (r : Recent) :
    Best mode p r ps (run mode p r ps) := by
  rw [run,schedule,order,List.foldl_nil]
  exact sound width valid mode p (initial r) 7 rfl

theorem size (v : Live) (rev : List Frame) (ps : List Phrase) :
    (prepare v rev ps).length = rev.length + ps.length := by
  induction ps generalizing v rev with
  | nil => rfl
  | cons q ps ih =>
    rw [prepare,ih,List.length_cons,List.length_cons];omega

theorem cells (mode : Config) (p : Rates) (v : Live) (ps : List Phrase) :
    (schedule mode p v ps).size = 8 := by
  rw [schedule,order,List.foldl_nil]
  cases ps <;> simp [build,emptyRow,fill]

end RCompress.Brotli.Encode.Optimal
