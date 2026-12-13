import RCompress.Algorithms.Synchronize
import RCompress.Formats.Deflate.SharedWriter

namespace RCompress.Deflate.Split.Shared
open LZ Bellman Reprice RCompress.Deflate.Dynamic

def history (a : Buffer) (i : Nat) := retain 32768 (LZ.before a i)
def localIndex (a : Buffer) (slots depth i n : Nat) :=
  index (history a i ++ segment a i n).toArray slots depth

variable {a : Buffer} {i n lo : Nat}

theorem matching (start : i ≤ n) (le : n ≤ a.size) (slots depth : Nat)
    {p : Price} (k : Kernel (index a slots depth).g p)
    (r : Kernel (localIndex a slots depth i n).g p)
    (rows : ∀ u, u < n-i → Graph.Mirror (index a slots depth).g
        (localIndex a slots depth i n).g (i+u) ((history a i).length+u) (n-(i+u)) →
      Span.restrict (n-(i+u)) (k.rows (i+u)) = r.rows ((history a i).length+u)) :
    Matching k r i (history a i).length n := by
  have size : (localIndex a slots depth i n).g.input.size = (history a i).length + (n-i) := by
    change (history a i ++ segment a i n).toArray.size = _
    rw [List.size_toArray,List.length_append,segment_size le]
  have mirror (u) (lt : u < n-i) : Graph.Mirror (index a slots depth).g
      (localIndex a slots depth i n).g (i+u) ((history a i).length+u) (n-(i+u)) :=
    Graph.align (by decide : 3 ≤ limits.minLength) start le slots depth u (Nat.le_of_lt lt)
  exact ⟨start,le,size,fun u lt => rows _ lt (mirror u lt),
    fun u lt => (mirror u lt).seeds (by omega)⟩

theorem fixed_path (low : lo ≤ i) (start : i ≤ n) (le : n ≤ a.size) (slots depth : Nat) :
    let x := index a slots depth
    suffix (x.primary.slice lo n) lo n i =
      (Reprice.first (history a i) (segment a i n) slots depth).tokens := by
  let x := index a slots depth
  let y := localIndex a slots depth i n
  have eq := matching start le slots depth x.primary y.primary
    (fun _ _ matchAt => matchAt.fixed x.sorted y.sorted)
  exact eq.path low

theorem same_prices (start : i ≤ n) (le : n ≤ a.size) (slots depth : Nat) (b : Books) (z : Nat) :
    let x := index a slots depth
    let task := indexed (history a i) (segment a i n) slots depth
    x.path i n b z = task.path b z := by
  let x := index a slots depth
  let y := localIndex a slots depth i n
  let f := fromDistance b.distances.toArray z
  let good := readyAt (flags b.distances.toArray z)
  have rows (w : Index) : (w.dynamicKernel b z).rows = w.g.ranked f := by
    have cert : Graph.SuffixCheap w.g.limits.window f good := by
      rw [w.profile];exact Reprice.certified _ _
    exact funext (Graph.guided_eq cert w.sorted)
  have eq := matching start le slots depth (x.dynamicKernel b z) (y.dynamicKernel b z)
    (fun _ _ matchAt => by rw [rows x,rows y];exact matchAt.priced x.sorted y.sorted f)
  let task := indexed (history a i) (segment a i n) slots depth
  have final := Method.guided.path_eq task (Graph.order limits _ slots depth)
  exact (eq.path (Nat.le_refl _)).trans (congrFun (congrFun final b) z)

end RCompress.Deflate.Split.Shared
