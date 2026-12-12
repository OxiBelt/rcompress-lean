import RCompress.Cost.Adaptive
import RCompress.Algorithms.RunSolver

namespace RCompress.LZ

theorem RunEnds.uniform (n i : Nat) (b : UInt8) (live : i < n) :
    count (Array.replicate n b) i = n-i := by
  have hi := (region (a := Array.replicate n b) (i := i) (by simpa)).2
  rw [Array.size_replicate] at hi
  have lo : (n-i-1)+1 ≤ count (Array.replicate n b) i := by
    refine covers.mpr ⟨by rw [Array.size_replicate];omega,?_⟩
    intro k bound
    simp [show i+k < n by omega,show i+1+k < n by omega]
  omega

namespace Graph
open Bellman

def Work.plus (a b : Work) : Work :=
  ⟨a.visits+b.visits,a.compared+b.compared,a.priced+b.priced⟩

variable {g : Graph} {i : Nat}

/-- The guard check is charged separately from comparisons during chain visits. -/
def leftWork (aux : Secondary g) (i : Nat) : Work :=
  if quick g.input i then
    ⟨0,0,cap (aux.first i).limits g.input i - (minimum g.limits-1)⟩
  else (aux.first i).meter i

def runWork (aux : Secondary g) (i : Nat) : Work :=
  if aux.cutoff i < minimum g.limits then (aux.second i).meter i
  else if cap g.limits g.input i ≤ aux.cutoff i then leftWork aux i
  else (leftWork aux i).plus ((aux.second i).meter i)

theorem run_cost (aux : Secondary g) (order : g.Ordered) (i : Nat) :
    let w := runWork aux i
    let l := (aux.first i).meter i
    let r := (aux.second i).meter i
    w.visits ≤ l.visits+r.visits ∧ w.compared ≤ l.compared+r.compared ∧
    w.priced ≤ cap g.limits g.input i - (minimum g.limits-1) := by
  have low := ((aux.first i).meter_cost i order).2.2
  have high := ((aux.second i).meter_cost i aux.sorted).2.2
  simp only [runWork,leftWork,Work.plus]
  split
  · simp only [cap,minimum,Secondary.second] at high ⊢
    omega
  · by_cases covers : cap g.limits g.input i ≤ aux.cutoff i <;>
      by_cases same : quick g.input i = true <;>
      simp only [covers,same,Bool.false_eq_true,↓reduceIte] <;>
      simp only [cap,minimum,Secondary.first,Secondary.second]
        at low high ⊢ <;> omega

theorem zero_visits (aux : Secondary g) (len : minimum g.limits ≤ aux.cutoff i)
    (all : cap g.limits g.input i ≤ aux.cutoff i) (same : quick g.input i = true) :
    runWork aux i = ⟨0,0,cap g.limits g.input i - (minimum g.limits-1)⟩ := by
  rw [runWork,ite_eq_right (Nat.not_lt_of_ge len),ite_eq_left all,leftWork,ite_eq_left same]
  simp only [cap,minimum,Secondary.first] at all ⊢
  congr 2
  omega

theorem uniform_work {p : Limits} (long : 3 ≤ p.minLength) (n i slots : Nat) (b : UInt8)
    (pos : 0 < i) (live : i+minimum p ≤ n) :
    let a := Array.replicate n b
    let graph := indexed p a slots p.window
    runWork (RunEnds.secondary graph slots long) i =
      ⟨0,0,min p.maxLength (n-i) - (minimum p-1)⟩ := by
  intro a graph
  have lim : i < n := by unfold minimum at live;omega
  have cut : (RunEnds.secondary graph slots long).cutoff i = n-i :=
    ((RunEnds.table_exact a).2 _ (Nat.zero_le i)).trans (RunEnds.uniform n i b lim)
  rw [zero_visits]
  · simp [graph,indexed,a,cap]
  · rw [cut];change minimum p ≤ n-i;omega
  · rw [cut];simp [graph,indexed,a,cap];omega
  · simp [quick,graph,indexed,a,pos,lim,show i-1 < n by omega]

theorem key_alone_fails :
    let a : Buffer := #[0,0,0,0,1]
    let key := RunEnds.key 64 a (RunEnds.table a)
    Edge Deflate.limits a 1 (.copy 1 3) ∧ key 0 ≠ key 1 := by
  simp only [edge_copy]
  refine ⟨⟨by decide,by decide,by decide,by decide,?_⟩,by decide +kernel⟩
  intro k less
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

end Graph
end RCompress.LZ
