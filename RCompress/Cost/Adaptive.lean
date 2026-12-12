import RCompress.Formats.Deflate.Partition

namespace RCompress.LZ.Graph
open HashIndex

structure Work where
  visits : Nat := 0
  compared : Nat := 0
  priced : Nat := 0
  deriving Repr, BEq

def Work.charge (w : Work) (probes extra : Nat) : Work :=
  ⟨w.visits+1,w.compared+probes,w.priced+extra⟩

/-- Instrument precisely the same successful comparisons as rising.
    A cap hit or expired position terminates before the next probe. -/
def metered (g : Graph) (i prior : Nat) (acc : Work) : Nat → List Nat → Work
  | 0, _ | _, [] => acc
  | k+1,j::js =>
    if cap g.limits g.input i ≤ prior ∨ g.limits.window < i-j then acc
    else
      let len := g.extension i j prior
      let checks := if j < i then probes g.input i j prior (cap g.limits g.input i) else 0
      let next := acc.charge checks (len-prior)
      if prior < len then metered g i len next k js
      else metered g i prior next k js

def meter (g : Graph) (i : Nat) := g.metered i (minimum g.limits-1) {} g.depth (row g.index i)

theorem metered_spec (g : Graph) (i prior : Nat) (acc : Work) (depth : Nat) (js : List Nat) :
    let work := g.metered i prior acc depth js
    work.visits ≤ acc.visits + depth ∧
    work.compared ≤ acc.compared + depth * cap g.limits g.input i ∧
    work.priced = acc.priced + ((g.rising i prior depth js).flatMap Span.tokens).length := by
  induction depth generalizing prior js acc with
  | zero => simp [rising,metered]
  | succ k ih =>
    cases js with
    | nil => simp [rising,metered]
    | cons j js =>
      simp only [rising,metered]
      split
      · simp
      have bound : (if j < i then probes g.input i j prior (cap g.limits g.input i)
          else 0) ≤ cap g.limits g.input i := by
        split
        · exact (probes_cap ..).1
        · exact Nat.zero_le _
      let next := acc.charge (if j < i then probes g.input i j prior (cap g.limits g.input i)
          else 0) (g.extension i j prior - prior)
      split
      next better =>
        have lower := ih (g.extension i j prior) next js
        simp only [next,Work.charge] at lower
        simp only [Work.charge,Nat.succ_mul,List.flatMap_cons,List.length_append,Span.tokens,List.length_map,
          List.length_range']
        omega
      next =>
        have upper := ih prior next js
        simp only [next,Work.charge] at upper
        simp only [Work.charge]
        rw [Nat.succ_mul]
        omega

theorem meter_cost (g : Graph) (i : Nat) (sorted : g.Ordered) :
    (g.meter i).visits ≤ g.depth ∧
    (g.meter i).compared ≤ g.depth * cap g.limits g.input i ∧
    (g.meter i).priced ≤ cap g.limits g.input i - (minimum g.limits-1) := by
  have h := g.metered_spec i (minimum g.limits-1) {} g.depth (row g.index i)
  simp only [Nat.zero_add] at h
  exact ⟨h.1,h.2.1,Nat.le_trans (Nat.le_of_eq h.2.2) (one_per_length sorted _)⟩

theorem split_prices {g : Graph} (aux : Secondary g) (sorted : g.Ordered) (i : Nat) :
    ((aux.first i).meter i).priced + ((aux.second i).meter i).priced ≤
      cap g.limits g.input i - (minimum g.limits-1) := by
  have low := ((aux.first i).meter_cost i sorted).2.2
  have high := ((aux.second i).meter_cost i aux.sorted).2.2
  simp only [cap,minimum,Secondary.first,Secondary.second] at low high ⊢
  omega

end RCompress.LZ.Graph
