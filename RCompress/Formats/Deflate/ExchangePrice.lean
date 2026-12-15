import RCompress.Formats.Deflate.XTreeModel

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ Pulse.Flank

/-- The input for a search within one alphabet. The neighboring
    runs are indexed over the combined width stream. -/
structure Market where
  direct : Prices
  positions : Array Site
  start : Nat
  counts : Array Nat

def market (p : Prices) (b : Books) (ts : List Token) (s : Side) : Market :=
  ⟨p,table (Joint.input b),s.start b,(weights s b ts).toArray⟩

def objective (p : Prices) (b : Books) (ts : List Token) :=
  energy p (Joint.input b) + size b ts

def wire (b : Books) (ts : List Token) :=
  3 + (Zeros.bits b).length + size b ts

def Market.frequency (m : Market) (i : Nat) := m.counts[i]?.getD 0

def Market.price (m : Market) (x : Move) :=
  pair m.direct m.positions (m.start+x.i) (m.start+x.j) x.u x.v + x.delta m.frequency

def Market.directed (m : Market) (i u v : Nat) :=
  single m.direct m.positions (m.start+i) u v + ((v:Int)-u)*m.frequency i

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ Pulse.Flank

def estimate (p : Prices) (b : Books) (ts : List Token) (x : Ticket) :=
  (market p b ts x.side).price x.move

variable {x : Ticket} {b : Books}

theorem charged_at (p : Prices) (b : Books) (ts : List Token) (s : Side) :
    (market p b ts s).frequency = PrefixCode.width (weights s b ts) := by
  funext i
  simp [Market.frequency,market,PrefixCode.width]

theorem forecast (ok : x.Valid b) (p : Prices) (ts : List Token) :
    estimate p b ts x = (objective p (revise b x ok) ts : Int) - objective p b ts := by
  obtain ⟨legal,eq⟩ := overall ok
  have header := pair_eq legal.1 legal.2.1 legal.2.2.1 legal.2.2.2.2.2 p
  rw [estimate,Market.price,charged_at,frequency_delta ok,objective,objective,eq]
  change pair p (table (Joint.input b)) (x.global b).i (x.global b).j
    (x.global b).u (x.global b).v + _ = _
  rw [header]
  unfold Move.apply;omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ

structure Sendable (b : Books) (ts : List Token) : Prop where
  size : CountsOK b
  legal : Legal .complete b.literals b.distances
  ready : Ready b.ll b.dd ts

structure Improves (p : Prices) (ts : List Token) (a b : Books) : Prop where
  send : Sendable b ts
  fit : Compatible (Joint.input a) (Joint.input b)
  le : objective p b ts ≤ objective p a ts

def decideMove (p : Prices) (b : Books) (ts : List Token) (x : Ticket) :=
  if ok : x.Valid b then
    if estimate p b ts x < 0 then revise b x ok else b
  else b

def commit (p : Prices) (b : Books) (ts : List Token) (offer : Option Ticket) :=
  match offer with
  | none => b
  | some x => decideMove p b ts x

variable {a b c : Books} {ts : List Token} {h out : Bytes} {p : Prices}

theorem self (p : Prices) (old : Sendable a ts) : Improves p ts a a :=
  ⟨old,Compatible.refl _,Nat.le_refl _⟩

theorem Improves.trans (x : Improves p ts a b) (y : Improves p ts b c) :
    Improves p ts a c := ⟨y.send,x.fit.trans y.fit,Nat.le_trans y.le x.le⟩

theorem committed (path : Expands limits h ts out) (send : Sendable b ts) (p : Prices)
    (offer : Option Ticket) : Improves p ts b (commit p b ts offer) := by
  cases offer with
  | none => exact self p send
  | some x =>
    rw [commit,decideMove]
    split
    next ok =>
      split
      next cheap =>
        obtain ⟨sz,ok'⟩ := retains ok send.size send.legal
        rw [forecast ok] at cheap
        exact ⟨⟨sz,ok',can_send ok path send.ready⟩,same ok,by omega⟩
      next => exact self p send
    next => exact self p send

theorem payment {x : Ticket} (ok : x.Valid b) (ts : List Token) (p : Prices) :
    (objective p (commit p b ts (some x)) ts : Int) =
      objective p b ts + min 0 (estimate p b ts x) := by
  rw [commit,decideMove,dite_eq_left ok,forecast ok]
  split <;> omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ

variable {a b : Books} {ts : List Token} {c : Joint.Choice}

theorem after_search (send : Sendable a ts)
    (hit : Zeros.pick (batches (Joint.input a)) = some c)
    (ok : Improves (Joint.Raw c.fields) ts a b) :
    wire b ts + (objective (Joint.Raw c.fields) a ts - objective (Joint.Raw c.fields) b ts) ≤ wire a ts := by
  have header := no_higher send.size send.legal ok.send.size ok.send.legal hit ok.fit
  have less := ok.le
  unfold wire objective at *
  omega

theorem fallback {h xs : Bytes} (send : Sendable a ts) (p : Prices) (path : LZ.Expands limits h ts xs)
    (x : Option Ticket) :
    objective p (commit p a ts x) ts ≤ objective p a ts :=
  (committed path send p x).le

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open RCompress.Deflate.Dynamic LZ

def pool (b : Books) := tickets .literal b ++ tickets .distance b

theorem all_moves {b : Books} {x : Ticket} : x ∈ pool b ↔ x.Valid b := by
  rw [pool,List.mem_append,listed,listed]
  cases x.side <;> simp

structure Board where
  l : Market
  d : Market

def board (p : Prices) (b : Books) (ts : List Token) : Board :=
  ⟨market p b ts .literal, market p b ts .distance⟩

def Board.price (q : Board) (x : Ticket) :=
  match x.side with
  | .literal => q.l.price x.move
  | .distance => q.d.price x.move

/-- Pass already materialized arrays into the reduction. -/
@[noinline] def Board.pick (q : Board) (xs : List Ticket) := xs.minOn? q.price

def quote (p : Prices) (b : Books) (ts : List Token) := (board p b ts).price

theorem quote_eq (p : Prices) (b : Books) (ts : List Token) :
    quote p b ts = estimate p b ts := by
  funext x
  rcases x with ⟨(_|_),_⟩ <;> rfl

def covers (p : Prices) (b : Books) (ts : List Token) (xs : List Ticket) :=
  (∀ x ∈ xs, x.Valid b) ∧ ∀ x, x.Valid b → ∃ y ∈ xs, estimate p b ts y ≤ estimate p b ts x

def Optimal (p : Prices) (b : Books) (ts : List Token) (x : Option Ticket) :=
  (∀ y, x = some y → y.Valid b) ∧ ∀ y (ok : y.Valid b),
    objective p (commit p b ts x) ts ≤ objective p (revise b y ok) ts

def oracle (p : Prices) (b : Books) (ts : List Token) := (board p b ts).pick (pool b)

theorem search {p : Prices} {b : Books} {ts : List Token} {xs : List Ticket}
    (ok : covers p b ts xs) : Optimal p b ts (xs.minOn? (quote p b ts)) := by
  rw [quote_eq]
  refine ⟨fun x h => ok.1 x (List.minOn?_mem h),?_⟩
  intro x valid
  obtain ⟨y,mem,price⟩ := ok.2 x valid
  have nonempty := List.ne_nil_of_mem mem
  let z := xs.minOn (estimate p b ts) nonempty
  have winner : xs.minOn? (estimate p b ts) = some z := List.minOn?_eq_some_minOn nonempty
  have realizes := ok.1 z (List.minOn_mem ..)
  have least : estimate p b ts z ≤ estimate p b ts x :=
    Int.le_trans (List.apply_minOn_le_of_mem mem) price
  rw [winner]
  have cost := payment realizes ts p
  rw [forecast valid] at least
  omega

theorem exact (p : Prices) (b : Books) (ts : List Token) : Optimal p b ts (oracle p b ts) :=
  search (xs := pool b) ⟨fun _ h => all_moves.mp h,fun x h => ⟨x,all_moves.mpr h,Int.le_refl _⟩⟩

end RCompress.Deflate.Describe.Transpose
