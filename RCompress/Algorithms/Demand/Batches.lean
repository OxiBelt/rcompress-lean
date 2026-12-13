import RCompress.Algorithms.Demand.DemandRun

namespace RCompress.LZ.Demand

structure Batches where
  need : Set
  groups : List (List Query)

def Batches.flat (s : Batches) : Script := ⟨s.need,s.groups.flatten⟩

def collect (cap b : Nat) (t : Token) (s : Batches) : Batches :=
  let front := advance cap b t ⟨s.need,[]⟩
  ⟨front.need,front.plan::s.groups⟩

def group (cap : Nat) (tasks : Reverse) (roots : Set) :=
  tasks.foldl (fun s x => collect cap x.1 x.2 s) (Batches.mk roots [])

def stages (cap b : Nat) (ts : List Token) (roots : Set) := group cap (tag b ts) roots

theorem stages_cons (cap b : Nat) (t : Token) (ts : List Token) (roots : Set) :
    stages cap b (t::ts) roots = collect cap b t (stages cap (b+t.size) ts roots) := by
  rw [stages,group,tag,List.foldl_append];rfl

theorem flat (cap b : Nat) (ts : List Token) (roots : Set) :
    (stages cap b ts roots).flat = solve cap b ts roots := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih =>
    rw [stages_cons,cons,← ih]
    simp only [Batches.flat,collect,advance,List.flatten_cons,List.append_nil]

theorem stage_need (cap b : Nat) (ts : List Token) (roots : Set) :
    (stages cap b ts roots).need = (solve cap b ts roots).need :=
  congrArg Script.need (flat ..)

theorem stage_count (cap b : Nat) (ts : List Token) (roots : Set) :
    (stages cap b ts roots).groups.length = ts.length := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih => rw [stages_cons,collect,List.length_cons,List.length_cons,ih]

end RCompress.LZ.Demand
