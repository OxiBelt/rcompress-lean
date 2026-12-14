import RCompress.Formats.Zstd.ArchiveGate
import RCompress.Core.BudgetFront

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

def sweep (ts : List Task) := Events.frontier fee (ts.map Task.options)

/-- The policy test is sufficient for the linear two-cap method.
    The remaining cases use one ordered sweep. -/
def quick (ts : List Task) :=
  if ts.all Task.shared then pair fee rounded (ts.map Task.options) else sweep ts

def curve (ps : List Piece) (allow : Select) := (quick (jobs allow ps)).map (shifted ps)

variable {ts : List Task} {ps : List Piece} {allow : Select} {c : Bill}

theorem short (ts : List Task) : ∀ opts ∈ ts.map Task.options, opts.length ≤ 2 := by
  intro opts hit
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
  exact Retarget.two ..

theorem sweep_iff : c ∈ sweep ts ↔ Optimal ts c := by
  rw [sweep,Events.exact (short ts),← frontier,exact]

theorem quick_eq : c ∈ quick ts ↔ c ∈ synchronize ts := by
  rw [quick]
  split
  next yes => rw [pair_iff (common yes),exact]
  next => rw [sweep_iff,frontier]

theorem same : c ∈ curve ps allow ↔ c ∈ bills ps allow := by
  simp only [curve,bills,List.mem_map,quick_eq]

theorem task_limit (ts : List Task) : (quick ts).length ≤ ts.length+1 := by
  rw [quick]
  split
  next =>
    cases ts with
    | nil => decide +kernel
    | cons t ts =>
      have := pair_bound fee rounded ((t::ts).map Task.options)
      rw [List.length_cons]
      omega
  next =>
    simpa only [sweep,List.length_map] using (Events.bounds fee (ts.map Task.options)).1

theorem limit (ps : List Piece) (allow : Select) : (curve ps allow).length ≤ ps.length+1 := by
  have le : (jobs allow ps).length ≤ ps.length := by
    induction ps with
    | nil => exact Nat.le_refl _
    | cons x ps ih => cases x <;> simp only [jobs,List.length_cons] <;> omega
  rw [curve,List.length_map]
  exact Nat.le_trans (task_limit _) (by omega)

end RCompress.Zstd.Retarget.Archive
