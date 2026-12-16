import RCompress.Formats.Deflate.Coupled.NibbleIndex

namespace RCompress.Deflate.Coupled.Nibble.Probe
open Wire

inductive Decision where
  | done (origin : Nat)
  | next (index : Index) (answer : Nat → Nat)

structure Plan where
  root : Index
  after : Nat → Decision

def Decision.answer (d : Decision) (atPos : Index → Nat) :=
  match d with
  | .done v => v
  | .next i f => f (atPos i)

def Decision.price (d : Decision) :=
  match d with
  | .done _ => 1
  | .next _ _ => 2

def Plan.node (p : Plan) (a : Window) := p.after (observe a p.root)
def Plan.exact (p : Plan) := ∀ a, (p.node a).answer (observe a) = a.val
def Plan.cost (p : Plan) (a : Window) := (p.node a).price
def Plan.read (p : Plan) (xs : Bytes) := (p.after (atByte xs p.root)).answer (atByte xs)

def adaptive : Plan where
  root := 8
  after m := match immediate m with
    | some i => .done i
    | none => if right m then .next 9 (fromRight m) else .next 7 (fromLeft m)

theorem valid : adaptive.exact := by
  intro a
  change (adaptive.after (observe a 8)).answer (observe a) = _
  have h : classify (observe a 7) (observe a 8) (observe a 9) = a.val := table a
  rw [← h]
  simp only [adaptive,classify]
  cases immediate (observe a 8) with
  | some => rfl
  | none => cases h' : right (observe a 8) <;> rfl

theorem identify {p : Plan} (ok : p.exact) (a : Window) (xs : Bytes) :
    p.read (lead a ++ xs) = a.val := by
  have eq : atByte (lead a ++ xs) = observe a := funext (observe_eq a xs)
  rw [Plan.read,eq]
  exact ok a

theorem nonconstant (i : Index) (f : Nat → Nat) :
    ¬ ∀ a : Window, f (observe a i) = a.val := by
  intro all
  have required : Separates [i] := by
    intro a b h
    apply Fin.ext
    rw [← all a,← all b,h i List.mem_cons_self]
  have := smallest required
  contradiction

end RCompress.Deflate.Coupled.Nibble.Probe
