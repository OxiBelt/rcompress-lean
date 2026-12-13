import RCompress.Spec.BurstRoutes

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

def Act.advances : Act → Bool
  | .hold _ => false
  | .push _ => true

structure Offer where
  act : Act
  amount : Nat

def offers (m : Config) (p : Rates) (s : Item) :=
  (menu s).filterMap fun a => (a.rate m p).map (Offer.mk a)

def cheapest (os : List Offer) (push : Bool) :=
  (os.filter fun x => x.act.advances == push).minOn? Offer.amount

def bids (m : Config) (p : Rates) (s : Item) : Bool → Option Offer :=
  let os := offers m p s
  let keep := cheapest os false
  let move := cheapest os true
  fun advance => if advance then move else keep

structure Line where
  amount : Nat
  actions : List Act
  deriving Inhabited, Repr, BEq

structure Column where
  a : Option Line
  b : Option Line
  c : Option Line
  d : Option Line
  deriving Inhabited

def Column.atCount (x : Column) : Count → Option Line
  | .zero => x.a
  | .one => x.b
  | .two => x.c
  | .many => x.d

def tabulate (f : Count → Option Line) := Column.mk (f .zero) (f .one) (f .two) (f .many)

def origins : Count → List (Bool × Count)
  | .zero => [(false,.zero)]
  | .one => [(false,.one),(true,.zero)]
  | .two => [(false,.two),(true,.one)]
  | .many => [(false,.many),(true,.two),(true,.many)]

def takeStep (moves : Bool → Option Offer) (b : Toll) (x : Column) (edge : Bool × Count) :
    Option Line := do
  let first ← moves edge.1
  let rest ← x.atCount edge.2
  let over ← first.act.over b edge.2
  return ⟨first.amount + over + rest.amount, first.act :: rest.actions⟩

def alternatives (moves : Bool → Option Offer) (b : Toll) (x : Column) (t : Count) :=
  (origins t).filterMap (takeStep moves b x)

def advance (m : Config) (p : Rates) (b : Toll) (x : Column) (s : Item) :=
  let moves := bids m p s
  tabulate fun t => (alternatives moves b x t).minOn? Line.amount

def constant : Column := ⟨some ⟨0,[]⟩,none,none,none⟩

def collect (m : Config) (p : Rates) (b : Toll) (ss : List Item) :=
  ss.reverse.foldl (advance m p b) constant

variable {m : Config} {p : Rates} {s : Item} {k : Nat} {a : Act} {t u : Count}
  {advanceFlag : Bool} {o : Offer} {d : Toll}

theorem entry (f : Count → Option Line) (t : Count) : (tabulate f).atCount t = f t := by
  cases t <;> rfl

theorem same (advanceFlag : Bool) :
    bids m p s advanceFlag = cheapest (offers m p s) advanceFlag := by
  cases advanceFlag <;> rfl

theorem placed : o ∈ offers m p s ↔ o.act ∈ menu s ∧ o.act.rate m p = some o.amount := by
  cases o
  simp [offers,Option.map_eq_some_iff]

theorem soundBid (found : bids m p s advanceFlag = some o) :
    o.act ∈ menu s ∧ o.act.rate m p = some o.amount ∧ o.act.advances = advanceFlag := by
  rw [same] at found
  obtain ⟨mem,on⟩ := List.mem_filter.mp (List.minOn?_mem found)
  exact ⟨(placed.mp mem).1,(placed.mp mem).2,beq_iff_eq.mp on⟩

theorem bestBid (mem : a ∈ menu s) (priced : a.rate m p = some k) :
    ∃ o, bids m p s a.advances = some o ∧ o.amount ≤ k := by
  have hit : Offer.mk a k ∈ (offers m p s).filter (fun x => x.act.advances == a.advances) :=
    List.mem_filter.mpr ⟨placed.mpr ⟨mem,priced⟩,beq_iff_eq.mpr rfl⟩
  rw [same,cheapest]
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem hit),List.apply_minOn_le_of_mem hit⟩

theorem follows : (a.advances,u) ∈ origins t ↔ a.change u = t := by
  cases a <;> cases t <;> cases u <;> simp [Act.advances,Act.change,origins,Count.succ]

theorem over_eq {c : Act} (eq : a.advances = c.advances) :
    a.over d t = c.over d t := by cases a <;> cases c <;> first | rfl | contradiction

end RCompress.Brotli.Encode.Optimal.Burst
