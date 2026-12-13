import RCompress.Algorithms.Rebase
import RCompress.Algorithms.Endpoint

namespace RCompress.LZ

def segment (a : Buffer) (i n : Nat) := (remaining a i).take (n-i)

variable {a : Buffer} {g : Graph} {p : Limits} {i lo n slots depth : Nat} {ts : List Token}

theorem segment_size (inside : n ≤ a.size) (i : Nat) :
    (segment a i n).length = n-i := by
  rw [segment,List.length_take,remaining_length];omega

theorem combined (a : Buffer) (start : i ≤ n) :
    (before a i ++ segment a i n).toArray = a.extract 0 n := by
  rw [before,segment,remaining,← List.take_add,Nat.add_sub_of_le start]
  apply Array.toList_inj.mp
  simp

theorem graph_slice (p : Limits) (min : 3 ≤ p.minLength) (start : i ≤ n)
    (le : n ≤ a.size) (slots depth : Nat) (ts : List Token) :
    let h := retain p.window (before a i)
    ((Graph.indexed p a slots depth).stopAt n).Route i ts ↔
    (Graph.indexed p (h++segment a i n).toArray slots depth).Route h.length ts := by
  dsimp only
  rw [Graph.prefix_route min le,← Graph.retained,combined a start,before_length,
    Nat.min_eq_left (by omega : i ≤ a.size)]

theorem segment_valid (start : i ≤ n) (path : (g.stopAt n).Route i ts) :
    Expands g.limits (before g.input i) ts (segment g.input i n) := by
  have valid := Graph.legal_route path
  rw [Parse,Graph.before_at g start,Graph.remaining_at] at valid
  exact valid

theorem Bellman.Kernel.at_cut {price : Bellman.Price} (k : Bellman.Kernel
    (Graph.indexed p a slots depth) price) (min : 3 ≤ p.minLength) (le : n ≤ a.size)
    (beginAt : lo ≤ i) (high : i ≤ n) :
    let h := retain p.window (before a i)
    let localGraph := Graph.indexed p (h++segment a i n).toArray slots depth
    let path := Bellman.suffix (k.slice lo n) lo n i
    localGraph.Route h.length path ∧
      ∀ other, localGraph.Route h.length other → Bellman.sum price path ≤ Bellman.sum price other := by
  obtain ⟨legal,best⟩ := k.suffix_ok le beginAt high
  exact ⟨(graph_slice p min high le _ _ _).mp legal,
    fun other alt => best other ((graph_slice p min high le _ _ _).mpr alt)⟩

end RCompress.LZ
