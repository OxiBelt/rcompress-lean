import RCompress.Reference.Scalar

/-!
A copy's dependence graph is a union of chains indexed by residue modulo
the distance. Reading the root of each chain removes all intra-copy edges.
No machine SIMD primitives or alignment assumptions are used.
-/
namespace RCompress.LZ

variable {h : Bytes} {d n i : Nat}

def origin (h : Bytes) (d i : Nat) := h.length - d + i % d

theorem origin_safe (hd : 0 < d) (hv : d ≤ h.length) (i : Nat) :
    h.length - d ≤ origin h d i ∧ origin h d i < h.length := by
  have := Nat.mod_lt i hd
  unfold origin
  omega

def lane (h : Bytes) (d i : Nat) : UInt8 := h[origin h d i]?.getD 0

def periodic (h : Bytes) (d n : Nat) : Bytes := (List.range n).map (lane h d)

@[simp] theorem periodic_length : (periodic h d n).length = n := by
  simp [periodic]

theorem periodic_read (hi : i < n) : (periodic h d n)[i]? = some (lane h d i) := by
  rw [periodic, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem periodic_spec (hd : 0 < d) (hv : d ≤ h.length) : Copy h d (periodic h d n) := by
  refine ⟨hd, hv, ?_⟩
  intro i hi
  rw [periodic_length] at hi
  rw [periodic_read hi]
  by_cases small : i < d
  · have ok : h.length - d + i < h.length := by omega
    rw [List.getElem?_append_left ok]
    simp [lane, origin, Nat.mod_eq_of_lt small, List.getElem?_eq_getElem ok]
  · rw [List.getElem?_append_right (by omega),
        show h.length - d + i - h.length = i - d by omega,
        periodic_read (by omega : i - d < n)]
    simp only [lane, origin, Nat.mod_eq_sub_mod (show i ≥ d by omega)]

theorem periodic_eq_scalar (hd : 0 < d) (hv : d ≤ h.length) :
    periodic h d n = scalar h d n := by
  simpa only [periodic_length] using (periodic_spec (n := n) hd hv).unique

/-- A finite execution plan. Entries count active lanes of consecutive
    waves. Width zero is treated as scalar in this executable function. -/
def schedule (w : Nat) (n : Nat) : List Nat :=
  if n = 0 then []
  else
    let b := min n (max 1 w)
    b :: schedule w (n - b)
termination_by n
decreasing_by omega

/-- Masked execution in program order between vectors. Each vector reads
    solely from the initial history and may run in any lane order. -/
def gather (h : Bytes) (d offset : Nat) : List Nat → Bytes
  | [] => []
  | k :: ks => (List.range' offset k).map (lane h d) ++ gather h d (offset+k) ks

theorem gather_plan (h : Bytes) (d offset : Nat) (ks : List Nat) :
    gather h d offset ks = (List.range' offset ks.sum).map (lane h d) := by
  induction ks generalizing offset with
  | nil => simp [gather]
  | cons k ks ih =>
    rw [gather, ih, ← List.map_append, List.range'_append_1, List.sum_cons]

theorem schedule_sum (w n : Nat) : (schedule w n).sum = n := by
  rw [schedule]
  split
  next eq => simp [eq]
  next ne =>
    simp only [List.sum_cons]
    rw [schedule_sum]
    omega
termination_by n
decreasing_by omega

def vectorCopy (h : Bytes) (d n w : Nat) := gather h d 0 (schedule w n)

theorem vector_eq_scalar (hd : 0 < d) (hv : d ≤ h.length) (w : Nat) :
    vectorCopy h d n w = scalar h d n := by
  rw [vectorCopy, gather_plan, schedule_sum, ← List.range_eq_range']
  exact periodic_eq_scalar hd hv

end RCompress.LZ
