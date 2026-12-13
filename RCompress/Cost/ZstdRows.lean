import RCompress.Formats.Zstd.ExactSource

namespace RCompress.Zstd.BitPath
open LZ

def Short (g : Graph) (rows : Rows) :=
  ∀ i, i ≤ g.input.size → (rows i).length ≤ 3

variable {g : Graph} {bank : Ranges} {rows : Rows} {j limit : Nat}

theorem offer_limit (short : Short g rows) (t : Token)
    (mem : t ∈ (g.thin j).flatMap Span.tokens) :
    (offers g rows j 0 t).length ≤ 4 := by
  obtain ⟨s,hit,token⟩ := List.mem_flatMap.mp mem
  cases t with
  | lit => simp [offers]
  | copy d n =>
    obtain ⟨rfl,lo,hi⟩ := Span.mem.mp token
    have fit := (Graph.thin_valid hit lo hi).1.move.2
    have small := short (j+n) fit
    simp [offers,atMatch]
    omega

/-- Count match proposals before filtering at one start. This count is
    independent of the number of already pending literals. -/
def proposed (bank : Ranges) (rows : Rows) (j : Nat) :=
  (((bank[j]?.getD []).flatMap Span.tokens).map fun t => match t with
    | .lit _ => 0
    | .copy _ n => 1+(rows (j+n)).length).sum

theorem proposal_count (g : Graph) (rows : Rows) (bank : Ranges) (j p : Nat) :
    (copies g bank rows j p).length = proposed bank rows j := by
  simp only [copies,proposed,spansAt]
  induction ((bank[j]?.getD []).flatMap Span.tokens) with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    cases t <;> simp [offers,atMatch,Nat.add_comm]

theorem proposal_limit (stored : Known g bank) (short : Short g rows) (live : j < g.input.size) :
    proposed bank rows j ≤ g.limits.maxLength * 4 := by
  rw [← proposal_count g _ _ _ 0,copies,stored j live]
  refine Nat.le_trans (flatMap_bound _ _ 4 (offer_limit short)) (Nat.mul_le_mul_right _ ?_)
  have := Graph.thin_bound g j
  unfold cap at this
  omega

/-- Every starting position in [j-limit,j] can reach j by literal
    recursion. The implementation evaluates it once from each start. -/
def visits (j limit : Nat) := min j limit + 1

theorem visits_exact (j limit : Nat) :
    (List.range' (j-limit) (visits j limit)).length = visits j limit ∧
    ∀ i, i ∈ List.range' (j-limit) (visits j limit) ↔ i ≤ j ∧ j-i ≤ limit := by
  refine ⟨List.length_range',fun i => ?_⟩
  rw [List.mem_range']
  unfold visits
  constructor
  · rintro ⟨k,lt,eq⟩;omega
  · rintro ⟨le,dist⟩
    exact ⟨i-(j-limit),by omega,by omega⟩

def charges (g : Graph) (limit : Nat) (bank : Ranges) (rows : Rows) :=
  ((List.range g.input.size).map fun j => visits j limit * proposed bank rows j).sum

theorem charge_limit (ready : Live g) (limit : Nat) :
    charges g limit (cache g) (view (build g limit)) ≤
      g.input.size*((limit+1)*(g.limits.maxLength*4)) := by
  have short : Short g (view (build g limit)) :=
    fun i hi => (built ready limit).2.2 i (Nat.zero_le _) hi
  let f := fun j => visits j limit * proposed (cache g) (view (build g limit)) j
  let k := (limit+1)*(g.limits.maxLength*4)
  have one (j : Nat) (lt : j < g.input.size) : f j ≤ k :=
    Nat.mul_le_mul (Nat.succ_le_succ (Nat.min_le_right ..))
      (proposal_limit (cached g ready.order) short lt)
  have all (xs : List Nat) (ok : ∀ i ∈ xs, i < g.input.size) :
      (xs.map f).sum ≤ xs.length*k := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
      exact Nat.add_le_add (one i head) (ih tail)
  simpa only [List.length_range,f,k,charges] using all (List.range g.input.size) (fun _ => List.mem_range.mp)

end RCompress.Zstd.BitPath
