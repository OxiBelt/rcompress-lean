import RCompress.Formats.Zstd.RingDecode

namespace RCompress.LZ.Ring

/-- Logical payload writes with in-place append and cyclic stores.
    The first overshoot also has to gather the retained old prefix. -/
def writes (w filled count : Nat) :=
  if w ≤ count then w
  else if filled = w then count
  else if filled+count ≤ w then count
  else w

def traffic (w filled : Nat) : List Nat → Nat
  | [] => 0
  | n::sizes => writes w filled n + traffic w (min w (filled+n)) sizes

def mandatory (w : Nat) (sizes : List Nat) := (sizes.map (min w)).sum

def bonus (w filled : Nat) := if filled < w then w-2 else 0

theorem price (w filled n : Nat) (ok : filled ≤ w) :
    min w n ≤ writes w filled n ∧
    writes w filled n + bonus w (min w (filled+n)) ≤ min w n + bonus w filled := by
  unfold writes bonus
  split <;> repeat' first | omega | split

theorem amortized (w filled : Nat) (sizes : List Nat) (ok : filled ≤ w) :
    mandatory w sizes ≤ traffic w filled sizes ∧
    traffic w filled sizes ≤ mandatory w sizes + bonus w filled := by
  induction sizes generalizing filled with
  | nil => simp [traffic,mandatory]
  | cons n ns ih =>
    have here := price w filled n ok
    specialize ih _ (Nat.min_le_left w (filled+n))
    rw [traffic,mandatory,List.map_cons,List.sum_cons]
    unfold mandatory at ih
    omega

theorem maximum (w : Nat) (sizes : List Nat) :
    traffic w 0 sizes ≤ mandatory w sizes + (w-2) := by
  have := (amortized w 0 sizes (Nat.zero_le _)).2
  unfold bonus at this;split at this <;> omega

theorem sharp (w : Nat) (ok : 2 ≤ w) :
    traffic w 0 [w-1,2] = mandatory w [w-1,2] + (w-2) := by
  simp only [traffic,mandatory,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,Nat.zero_add,Nat.min_eq_right (Nat.sub_le w 1),Nat.min_eq_right ok]
  unfold writes
  repeat' first | omega | split

end RCompress.LZ.Ring

namespace RCompress.Zstd.SplitReplay

/-- Exact number of copy positions routed to each source. -/
def quota (old current d n : Nat) :=
  let immutable := min n (d-(old+current))
  let beforeLocal := min n (d-current)
  (immutable,beforeLocal-immutable,n-beforeLocal)

theorem classify (old current d n : Nat) :
    let (x,y,z) := quota old current d n
    x+y+z = n ∧ ∀ i < n,
      (i < x ↔ old+current+i < d) ∧
      (x ≤ i ∧ i < x+y ↔ current+i < d ∧ d ≤ old+current+i) ∧
      (x+y ≤ i ↔ d ≤ current+i) := by
  simp only [quota]
  exact ⟨by omega,fun i _ => by omega⟩

theorem count (old current d n : Nat) :
    let (x,y,_) := quota old current d n
    x = min (d-(old+current)) n ∧
      y = LZ.Tape.headCount (current+x) d (n-x) := by
  simp only [quota,LZ.Tape.headCount]
  omega

end RCompress.Zstd.SplitReplay
