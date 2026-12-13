import RCompress.Algorithms.Demand.DemandPrepare

namespace RCompress.LZ.Demand

def Usable (p : Limits) (cap : Nat) (q : Query) :=
  q.base < finish q ∧ finish q ≤ q.base+max 1 p.maxLength ∧
    ∀ j ∈ q.needs cap, q.base-p.window ≤ j ∧ j ≤ q.base

variable {cap slots : Nat} {p : Limits} {h x : Bytes} {ts : List Token} {roots : Set}

theorem usable (valid : Expands p h ts x) (cap : Nat)
    (fit : ∀ i ∈ roots, i ≤ h.length+x.length) :
    ∀ q ∈ (solve cap h.length ts roots).plan, Usable p cap q := by
  induction valid with
  | nil => simp [nil]
  | @cons h t ts x y step later ih =>
    have bound : ∀ i ∈ roots, i ≤ (h++x).length+y.length := by
      simpa only [List.length_append,Nat.add_assoc] using fit
    have hi := (exact later cap bound).shape.lo
    rw [cons,← step.size,← List.length_append]
    intro q mem
    rw [advance] at mem
    rcases List.mem_append.mp mem with early|future
    · obtain ⟨j,inside,rfl⟩ := List.mem_map.mp early
      obtain ⟨got,lo⟩ := (partition _ _ _).2.mp inside
      have high := hi j got
      rw [List.length_append] at high
      have limit := step.bounded
      refine ⟨?_,?_,fun i src => step.address (n := j-h.length) src⟩ <;>
        simp only [atPos,finish] <;> omega
    · exact ih bound q future

def Separate (slots cap : Nat) (q : Query) :=
  ∀ i ∈ q.needs cap, ∀ j ∈ q.needs cap, i ≠ j → i%slots ≠ j%slots

def Clear (slots cap : Nat) (q r : Query) :=
  q.base = r.base → ∀ i ∈ r.needs cap, finish q % slots ≠ i % slots

def Safe (slots cap : Nat) (queries : List Query) :=
  (∀ q ∈ queries, Separate slots cap q) ∧ queries.Pairwise (Clear slots cap)

def Uniform (p : Limits) (slots cap : Nat) :=
  ∀ (h : Bytes) (ts : List Token) (x : Bytes), Expands p h ts x →
    Safe slots cap (solve cap h.length ts (last (h.length+x.length))).plan

end RCompress.LZ.Demand
