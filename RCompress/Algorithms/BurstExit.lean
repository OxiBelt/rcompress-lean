import RCompress.Algorithms.BurstMin

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

def landing (a : Shape) : List Item → Shape
  | [] => a
  | _::ss => landing (a.tick true) ss

def endpoint (v : Live) (ss : List Item) : Live := ⟨v.base,landing v.allowed ss⟩

variable {v : Live} {m : Config} {p : Rates} {b : Toll} {ss : List Item}
  {n : Nat} {i : Slot} {as : List Act} {t : Count} {s : Shape}

theorem exits (route : Route m p b ss as t n) (enabled : s.enabled i) :
    (landing s ss).enabled (exitAt i t) := by
  induction route generalizing s i with
  | nil => exact enabled
  | @cons _ a _ _ _ _ _ _ _ _ _ _ ih =>
    rw [landing]
    cases a with
    | hold => exact ih ((transition ..).mpr (.inl ⟨rfl,enabled⟩))
    | push =>
      rw [Act.change,through]
      exact ih ((transition ..).mpr (.inr ⟨i,enabled,by simp [stepIndex,hop]⟩))

theorem endpoint_eq (v : Live) (ss : List Item) :
    v.scan (segment v.base.last ss) = endpoint v ss := by
  induction ss generalizing v with
  | nil => rfl
  | cons s ss ih =>
    let w := Live.mk v.base (v.allowed.tick true)
    have next : v.next (s.part v.base.last) = w := by simp [Item.part,Live.next,move,w]
    rw [segment,List.map_cons,Live.scan,List.foldl_cons,next]
    exact ih w

def emitRev (f : Pass) (i : Slot) (acc : List Packet) : List Act → List Packet
  | [] => acc
  | a::as => emitRev f (a.next i) (a.packet f i::acc) as

theorem reversed (f : Pass) (i : Slot) (acc : List Packet) (as : List Act) :
    emitRev f i acc as = (render f i as).reverse ++ acc := by
  induction as generalizing i acc with
  | nil => rfl
  | cons a as ih => simp [emitRev,render,ih]

structure Score where
  cost : Nat
  moves : List Act
  later : List Packet

def expand (f : Pass) (i : Slot) (x : Score) :=
  Answer.mk x.cost (render f i x.moves ++ x.later)

def restore (f : Pass) (i : Slot) (x : Score) :=
  Answer.mk x.cost ((emitRev f i [] x.moves).reverseAux x.later)

@[csimp] theorem expanded : expand = restore := by
  funext f i x
  simp [restore,reversed,List.reverseAux_eq,expand]

def total (d : Toll) (x : Column) (later : Row) (i : Slot) (t : Count) : Option Score := do
  let plan ← x.atCount t
  let extra ← rent d i t
  let tail ← get later (exitAt i t)
  return ⟨plan.amount+extra+tail.amount,plan.actions,tail.packets⟩

def candidates (d : Toll) (x : Column) (later : Row) (i : Slot) :=
  [Count.zero,.one,.two,.many].filterMap (total d x later i)

def applyTo (f : Pass) (x : Column) (later : Row) (i : Slot) :=
  ((candidates (bill f) x later i).minOn? Score.cost).map (expand f i)

def transform (m : Config) (p : Rates) (v : Live) (ss : List Item) (later : Row) : Row :=
  let f := memo m p v.base
  let x := collect m p (bill f) ss
  Array.ofFn fun i : Slot =>
    if v.allowed.enabled i then applyTo f x later i else none

end RCompress.Brotli.Encode.Optimal.Burst
