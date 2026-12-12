import RCompress.Formats.Container.Frame

namespace RCompress.Container

/-- Grammar on the data subsequence. The Boolean says whether a first
    partial chunk has already occurred without a corresponding last. -/
inductive Parts : Bool → List Part → Prop where
  | empty : Parts false []
  | whole {ps} : Parts false ps → Parts false (.whole :: ps)
  | first {ps} : Parts true ps → Parts false (.first :: ps)
  | middle {ps} : Parts true ps → Parts true (.middle :: ps)
  | last {ps} : Parts false ps → Parts true (.last :: ps)

def Part.starts (part : Part) := match part with
  | .whole | .first => true
  | _ => false

def Part.ends (part : Part) := match part with
  | .whole | .last => true
  | _ => false

theorem Parts.balance {opened : Bool} {ps : List Part} (h : Parts opened ps) :
    ps.countP Part.ends = ps.countP Part.starts + opened.toNat := by
  induction h <;> simp [List.countP_cons,Part.ends,Part.starts, *] <;> omega

inductive Event where
  | before
  | part (p : Part)
  | after
  | other
  deriving Repr, BEq, DecidableEq

def event (c : Located) : Option Event :=
  match c.chunk.value with
  | .padding _ => none
  | .content h _ _ => some (match h.kind with
    | .metadata => .before
    | .post => .after
    | .data p _ => .part p
    | _ => .other)
  | _ => some .other

def Event.data : Event → Option Part
  | .part p => some p
  | _ => none

def Event.starts : Event → Bool
  | .part p => p.starts
  | _ => false

def Event.ends : Event → Bool
  | .part p => p.ends
  | _ => false

def Adjacent (a b : Event) :=
  (a = .before → b.starts = true) ∧ (b = .after → a.ends = true)

instance (a b : Event) : Decidable (Adjacent a b) := by unfold Adjacent;infer_instance

/-- Endpoints use a non-data sentinel. Padding is erased before
    considering adjacency, including at either end of a resource. -/
def Borders (prev : Event) : List Event → Prop
  | [] => Adjacent prev .other
  | a::as => Adjacent prev a ∧ Borders a as

def ValidOrder (xs : List Event) :=
  Parts false (xs.filterMap Event.data) ∧ Borders .other xs

def move (opened : Bool) (event : Event) : Option Bool :=
  match event with
  | .part p => if opened = p.starts then none else some (!p.ends)
  | _ => some opened

theorem move_iff (opened : Bool) (e : Event) (xs : List Event) :
    Parts opened ((e::xs).filterMap Event.data) ↔
      ∃ b, move opened e = some b ∧ Parts b (xs.filterMap Event.data) := by
  cases e with
  | part p =>
    simp only [List.filterMap_cons,Event.data]
    cases p <;> cases opened <;> simp [move,Part.starts,Part.ends]
    all_goals first
    | exact fun h => nomatch h
    | constructor
      · intro h;cases h;assumption
      · intro h;constructor;assumption
  | _ => simp [List.filterMap_cons,Event.data,move]

/-- One pass checks both automata in lockstep. The counter increments
    on resource starts, including resources hidden from implicit output. -/
def scan (opened : Bool) (prev : Event) (seen : Nat) : List Event → Option Nat
  | [] => if !opened && decide (prev ≠ .before) then some seen else none
  | e::xs =>
    if Adjacent prev e then do
      let b ← move opened e
      scan b e (seen + e.starts.toNat) xs
    else none

theorem scan_iff {opened : Bool} {prev : Event} {seen n : Nat} {xs : List Event} :
    scan opened prev seen xs = some n ↔
      Parts opened (xs.filterMap Event.data) ∧ Borders prev xs ∧
        n = seen + xs.countP Event.starts := by
  induction xs generalizing opened prev seen with
  | nil =>
    cases opened with
    | false =>
      have ok : Parts false [] := .empty
      simp [scan,Borders,Adjacent,Event.starts,ok]
      grind
    | true =>
      have bad : ¬Parts true [] := fun h => by cases h
      simp [scan,bad]
  | cons e xs ih =>
    rw [scan,move_iff,Borders,List.countP_cons]
    by_cases ok : Adjacent prev e
    · rw [ite_eq_left ok,Option.bind_eq_bind,Option.bind_eq_some_iff]
      simp only [ih,ok,true_and]
      have eq : seen + e.starts.toNat + xs.countP Event.starts =
          seen + (xs.countP Event.starts + if e.starts then 1 else 0) := by
        cases e.starts <;> simp <;> omega
      simp only [eq]
      grind
    · simp [ok]

def checkOrder (cs : List Located) : Option Nat :=
  scan false .other 0 (cs.filterMap event)

theorem order_iff {cs : List Located} {n : Nat} :
    checkOrder cs = some n ↔
      ValidOrder (cs.filterMap event) ∧ n = (cs.filterMap event).countP Event.starts := by
  rw [checkOrder,scan_iff]
  simp only [ValidOrder,Nat.zero_add,and_assoc]

end RCompress.Container
