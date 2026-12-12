import RCompress.Cost.IndexedBill

/-!
A local shortest-path certificate over the indexed LZ graph. It is
independent of the order of computation and storage layout. Scores are
additive and stateless. A table is a mathematical read function.
-/
namespace RCompress.LZ.Bellman

abbrev Price := Token → Nat

def sum (price : Price) (ts : List Token) := (ts.map price).sum

theorem sum_cons (p : Price) (t : Token) (ts : List Token) :
    sum p (t::ts) = p t + sum p ts := rfl

theorem sum_bill (price : Price) (ts : List Token) (width : Nat) :
    sum price ts = (bill (directCharge price width) ts).bits := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [sum_cons,ih,bill]
    cases t <;> rfl

structure Node where
  score : Nat
  first : Token
  deriving BEq, Repr, DecidableEq, Inhabited

def terminal : Node := ⟨0,.lit 0⟩

abbrev View := Nat → Node
abbrev Values := Nat → Nat

def costs (table : View) : Values := fun i => (table i).score
def offer (p : Price) (tail : Values) (i : Nat) (t : Token) := p t + tail (i+t.size)

structure Local (g : Graph) (p : Price) (tail : Values) (i : Nat) (v : Node) : Prop where
  legal : g.Allowed i v.first
  exact : v.score = offer p tail i v.first
  lower : ∀ t, g.Allowed i t → v.score ≤ offer p tail i t

structure Certificate (g : Graph) (p : Price) (table : View) (lo : Nat) : Prop where
  endCost : (table g.input.size).score = 0
  step : ∀ i, lo ≤ i → i < g.input.size → Local g p (costs table) i (table i)

variable {g : Graph} {p : Price} {table table' : View} {i j lo : Nat} {v : Node}

theorem offer_congr {t : Token} (ok : g.Allowed j t) (le : i ≤ j)
    (eq : ∀ a, i < a → a ≤ g.input.size → table a = table' a) :
    offer p (costs table) j t = offer p (costs table') j t := by
  have := ok.1.move
  simp only [offer,costs,eq _ (by omega : i < j+t.size) this.2]

theorem Local.transport (h : Local g p (costs table) j v) (le : i ≤ j)
    (eq : ∀ a, i < a → a ≤ g.input.size → table a = table' a) :
    Local g p (costs table') j v :=
  ⟨h.legal,h.exact.trans (offer_congr h.legal le eq),fun t ok =>
    (offer_congr (p := p) ok le eq) ▸ h.lower t ok⟩

theorem Certificate.extend (prior : Certificate g p table (i+1)) (inside : i < g.input.size)
    (here : Local g p (costs table) i (table' i))
    (same : ∀ a, i < a → a ≤ g.input.size → table a = table' a) :
    Certificate g p table' i := by
  refine ⟨by rw [← same _ inside (Nat.le_refl _),prior.endCost],?_⟩
  intro j le live
  by_cases eq : i = j
  · subst j;exact here.transport le same
  · rw [← same j (by omega) (by omega)]
    exact (prior.step j (by omega) live).transport le same

theorem Certificate.lower (ok : Certificate g p table lo) (le : lo ≤ i)
    (inside : i ≤ g.input.size) {ts : List Token} (path : g.Route i ts) :
    (table i).score ≤ sum p ts := by
  induction ts generalizing i with
  | nil =>
    rw [Graph.Route] at path
    rw [Nat.le_antisymm inside path,ok.endCost]
    exact Nat.zero_le _
  | cons t ts ih =>
    rw [Graph.Route] at path
    have step := path.1.1.move
    have chosen := (ok.step _ le (by omega)).lower t path.1
    exact Nat.le_trans chosen (Nat.add_le_add_left (ih (by omega) step.2 path.2) _)

def follow (ok : Certificate g p table 0) : g.Strategy :=
  ⟨fun x => (table x).first,fun x live => (ok.step x (Nat.zero_le _) live).legal⟩

def trace (ok : Certificate g p table 0) (i : Nat) := Graph.parse (follow ok) i

theorem route (ok : Certificate g p table 0) (i : Nat) : g.Route i (trace ok i) :=
  Graph.parse_ok ..

theorem price (ok : Certificate g p table 0) (i : Nat) (inside : i ≤ g.input.size) :
    sum p (trace ok i) = (table i).score := by
  rw [trace,Graph.parse,Graph.walk]
  split
  next lt =>
    let t := (table i).first
    have atPos := ok.step i (Nat.zero_le _) lt
    have step := atPos.legal.1.move
    have tail := price ok (i+t.size) step.2
    have link := Graph.walk_acc (follow ok) (i+t.size) [] [t]
    rw [List.nil_append,List.reverse_singleton] at link
    change sum p (Graph.walk _ (i+t.size) [t]) = _
    rw [link,List.singleton_append,sum_cons]
    exact (congrArg (p t + ·) tail).trans atPos.exact.symm
  next endPos =>
    rw [Nat.le_antisymm inside (Nat.le_of_not_gt endPos),ok.endCost]
    rfl
termination_by g.input.size-i
decreasing_by
  have := (ok.step i (Nat.zero_le _) (by assumption)).legal.1.move
  omega

theorem optimal (ok : Certificate g p table 0) (inside : i ≤ g.input.size)
    {ts : List Token} (path : g.Route i ts) : sum p (trace ok i) ≤ sum p ts :=
  Nat.le_trans (Nat.le_of_eq (price ok i inside)) (ok.lower (Nat.zero_le _) inside path)

end RCompress.LZ.Bellman
