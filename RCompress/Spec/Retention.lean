import Std

namespace RCompress.Retention

/-!
  A block can retain the current state or install a state from its menu.
  The price of an installation, its output and its successor are all
  independent of the incoming state. Costs are nonnegative and additive.
-/

variable {S V : Type}

structure Payload (V : Type) where
  fee : Nat
  word : V

structure Action (S V : Type) where
  state : S
  item : Payload V

structure Row (S V : Type) where
  hold : S → Payload V
  menu : List (Action S V)

def Row.keep (r : Row S V) (s : S) : Action S V := ⟨s,r.hold s⟩

inductive Walk : List (Row S V) → S → List (Action S V) → Prop where
  | nil (s) : Walk [] s []
  | step {s a r rows tail} :
      (a = r.keep s ∨ a ∈ r.menu) →
      Walk rows a.state tail → Walk (r :: rows) s (a :: tail)

def bill (path : List (Action S V)) := (path.map (·.item.fee)).sum

@[simp] theorem bill_step (a : Action S V) (path : List (Action S V)) :
    bill (a::path) = a.item.fee + bill path := rfl

def enumerate : List (Row S V) → S → List (List (Action S V))
  | [],_ => [[]]
  | r::rs,s => (r.keep s :: r.menu).flatMap fun a =>
    (enumerate rs a.state).map (a::·)

variable {s : S} {r : Row S V} {rs : List (Row S V)} {path : List (Action S V)}

theorem enumerated : path ∈ enumerate rs s ↔ Walk rs s path := by
  induction rs generalizing s path with
  | nil =>
    constructor
    · intro h
      have : path = [] := by simpa [enumerate] using h
      subst path;exact .nil _
    · intro h;cases h;simp [enumerate]
  | cons r rs ih =>
    constructor
    · intro mem
      obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp mem
      obtain ⟨tail,h,rfl⟩ := List.mem_map.mp m
      exact .step (List.mem_cons.mp ha) (ih.mp h)
    · intro ok
      cases ok with
      | @step _ a _ _ tail first rest =>
        exact List.mem_flatMap.mpr ⟨a,List.mem_cons.mpr first,List.mem_map.mpr ⟨tail,ih.mpr rest,rfl⟩⟩

theorem Walk.count (h : Walk rs s path) : path.length = rs.length := by
  induction h with
  | nil => rfl
  | step _ _ ih => exact congrArg Nat.succ ih

/-- Hold counts are implicit on the wire. Only replacements occupy
    trace nodes. A node records the length of the following hold run. -/
structure Quote (S V : Type) where
  cost : Nat
  wait : Nat
  marks : List (Action S V × Nat)

def Quote.stay (d : Nat) (q : Quote S V) : Quote S V :=
  ⟨d+q.cost,q.wait+1,q.marks⟩

def Quote.change (a : Action S V) (q : Quote S V) : Quote S V :=
  ⟨a.item.fee+q.cost,0,(a,q.wait)::q.marks⟩

def replay : List (Row S V) → S → Nat → List (Action S V × Nat) → List (Action S V)
  | [],_,_,_ => []
  | _::rs,_,0,(a,k)::later => a :: replay rs a.state k later
  | r::rs,s,n,ms => r.keep s :: replay rs s (n-1) ms

def Quote.trace (q : Quote S V) (rows : List (Row S V)) (s : S) :=
  replay rows s q.wait q.marks

def Quote.Valid (q : Quote S V) (rs : List (Row S V)) (s : S) :=
  Walk rs s (q.trace rs s) ∧ bill (q.trace rs s) = q.cost ∧ q.wait+q.marks.length ≤ rs.length

theorem Quote.held {q : Quote S V} (h : q.Valid rs s) (r : Row S V) :
    (q.stay (r.hold s).fee).Valid (r::rs) s := by
  have eq : (q.stay (r.hold s).fee).trace (r::rs) s = r.keep s :: q.trace rs s := by
    simp [Quote.trace,stay,replay]
  rw [Valid,eq,bill_step,h.2.1]
  exact ⟨.step (.inl rfl) h.1,rfl,by simp only [stay,List.length_cons];have := h.2.2;omega⟩

theorem Quote.changed {q : Quote S V} {a : Action S V} (h : q.Valid rs a.state)
    (mem : a ∈ r.menu) (s : S) : (q.change a).Valid (r::rs) s := by
  have eq : (q.change a).trace (r::rs) s = a :: q.trace rs a.state := by
    simp [Quote.trace,change,replay]
  rw [Valid,eq,bill_step,h.2.1]
  exact ⟨.step (.inr mem) h.1,rfl,by simp only [change,List.length_cons];have := h.2.2;omega⟩

end RCompress.Retention
