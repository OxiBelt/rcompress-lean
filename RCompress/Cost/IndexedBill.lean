import RCompress.Cost.Greedy

namespace RCompress.LZ

def tallyCost (charge : Token → Cost) (tokens : List Token) :=
  tokens.foldl (fun acc t => acc.thenDo (charge t)) Cost.zero

theorem tallyCost_eq (charge : Token → Cost) (tokens : List Token) :
    tallyCost charge tokens = bill charge tokens := by
  have add (acc : Cost) (ts : List Token) :
      ts.foldl (fun a t => a.thenDo (charge t)) acc = acc.thenDo (bill charge ts) := by
    induction ts generalizing acc with
    | nil => simp [bill]
    | cons t ts ih => rw [List.foldl_cons,ih,bill,Cost.then_assoc]
  exact (add _ _).trans (Cost.zero_then _)

namespace Graph
open HashIndex

def totals (g : Graph) (start : Nat) (acc : Counts) : List Token → Counts
  | [] => acc
  | t::ts =>
    let here := g.tally start (g.seed start) g.depth (row g.index start)
    g.totals (start+t.size) (acc.plus here) ts

theorem totals_eq (g : Graph) (start : Nat) (acc : Counts) (ts : List Token) :
    g.totals start acc ts = acc.plus (g.accounting start ts) := by
  induction ts generalizing start acc with
  | nil => rfl
  | cons t ts ih =>
    rw [totals,ih,accounting]
    simp [Counts.plus,Nat.add_assoc]

def measure (g : Graph) (start : Nat) (ts : List Token) := g.totals start {} ts

theorem measure_eq (g : Graph) (start : Nat) (ts : List Token) :
    g.measure start ts = g.accounting start ts := by
  rw [measure,totals_eq]
  simp [Counts.plus]

theorem measure_bound {g : Graph} (order : g.Ordered) (start : Nat) :
    let parsed := parse (greedy g order) start
    let cost := g.measure start parsed
    cost.guarded ≤ g.depth * ((g.input.size-start)*(1+g.extra)) := by
  have h := (picks_greedy order start).cost
  dsimp only
  rw [measure_eq]
  obtain ⟨bound,_,le,lt⟩ := h
  rw [Nat.mul_add (g.input.size-start),Nat.mul_one]
  exact Nat.le_trans le (Nat.le_trans lt (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)))

theorem monotone {g : Graph} {u v : Nat} (more : u ≤ v) {i : Nat} {t : Token}
    (h : ({g with depth := u} : Graph).Allowed i t) :
    ({g with depth := v} : Graph).Allowed i t := by
  refine ⟨h.1,?_⟩
  cases t with
  | lit => trivial
  | copy =>
    exact (List.take_sublist_take_left (l := row g.index i) more).subset h.2

theorem monotone_route {g : Graph} {u v : Nat} (more : u ≤ v) {i : Nat} {ts : List Token}
    (h : ({g with depth := u} : Graph).Route i ts) :
    ({g with depth := v} : Graph).Route i ts := by
  induction ts generalizing i with
  | nil => exact h
  | cons x xs ih =>
    rw [Route] at h ⊢
    exact ⟨monotone more h.1,ih h.2⟩

end Graph
end RCompress.LZ
