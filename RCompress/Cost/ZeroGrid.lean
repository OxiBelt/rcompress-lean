import RCompress.Formats.Deflate.ZeroHeader

namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic Joint

def setup (ms : List Batch) :=
  let fill := ((List.range' 1 (longest ms)).map
    (fun k => casesAt (some 0) 0 (min k 10))).sum
  let first := (ms.map (fun b => casesAt none 0 (min b.size 10))).sum
  fill + first

def probes (n k : Nat) :=
  if n < 11*k ∨ n ≤ 138*k then 0 else (range n k).length

/-- Only k > 0 uses a previously built suffix table for interval
    lookups. k = 0 is the first command step charged by setup. -/
def residualReads (ms : List Batch) :=
  (ms.map fun b => probes b.size 1 + probes b.size 2 + probes b.size 3).sum

theorem short (n : Nat) :
    casesAt (some 0) 0 (min n 10) ≤ 13 ∧ casesAt none 0 (min n 10) ≤ 9 := by
  simp [casesAt,options,gate,window_size]
  split <;> simp <;> omega

theorem setup_bound (ms : List Batch) :
    setup ms ≤ 13*longest ms + 9*ms.length := by
  have fill := map_total (fun k => casesAt (some 0) 0 (min k 10))
    (List.range' 1 (longest ms)) 13 (fun k _ => (short k).1)
  rw [List.length_range'] at fill
  exact Nat.add_le_add fill (map_total _ ms 9 (fun b _ => (short b.size).2))

theorem range_reads (n : Nat) (cap : n ≤ 318) :
    probes n 1 + probes n 2 + probes n 3 ≤ 2*n := by
  simp only [probes,range,List.length_range']
  repeat' first | omega | split

theorem residual_bound (ms : List Batch) (ok : Bound ms) :
    residualReads ms ≤ 2*(ms.map Batch.size).sum := by
  induction ms with
  | nil => simp [residualReads]
  | cons b ms ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    exact (by
      rw [residualReads,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (range_reads _ first) (ih tail))

def terms (us : List Curve) := (us.map List.length).sum

theorem entries (bs : List Batch) (r a z : Nat) :
    terms (pricesFor bs r a z) ≤ 4*(group bs 0).length := by
  unfold terms pricesFor
  rw [List.map_map]
  exact map_total _ _ _ (fun _ _ => curve_length ..)

theorem entries_at (bs : List Batch) (r : Nat) {a z : Nat} (small : a < 8) (last : z < 8) :
    terms (((prepare bs r)[a]?.getD #[])[z]?.getD []) ≤ 4*(group bs 0).length := by
  simpa [prepare,small,last] using entries bs r a z

theorem grid_bound (bs : List Batch) (r : Nat) :
    (prepare bs r).size = 8 ∧
    ∀ i < 8, ((prepare bs r)[i]?.getD #[]).size = 8 := by
  simp [prepare];intro i h;simp [h]

theorem total_zero (ms : List Batch) (width : (ms.map Batch.size).sum ≤ 318) :
    512*(setup ms + residualReads ms) + 4096*(4*ms.length) ≤ 9117696 := by
  have length : ms.length ≤ (ms.map Batch.size).sum := by
    clear width
    induction ms with
    | nil => simp
    | cons b ms ih => simp only [List.length_cons,List.map_cons,List.sum_cons,Batch.size];omega
  have cap : Bound ms := by
    intro b mem
    obtain ⟨x,y,eq⟩ := List.mem_iff_append.mp mem
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at width
    omega
  have upper := setup_bound ms
  have count := residual_bound ms cap
  have size : longest ms ≤ 318 := (size_range _ _).mpr cap
  omega

end RCompress.Deflate.Describe.Zeros
