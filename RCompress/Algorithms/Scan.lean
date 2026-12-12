import RCompress.Algorithms.Match

/-!
Fuse the dominance pass with distance probing. If the current wave count
cannot improve the retained minimum, no equality check is needed. On
reaching a universal lower bound for the wave count, stop the scan.
-/
namespace RCompress.LZ

structure Scan where
  keep : List Nat
  visits : Nat
  probes : Nat
  deriving Repr, DecidableEq

def Scan.push (r : Scan) (x : Nat) : Scan :=
  ⟨x :: r.keep, r.visits + 1, r.probes + 1⟩

def Scan.skip (r : Scan) (charge : Nat) : Scan :=
  ⟨r.keep, r.visits + 1, r.probes + charge⟩

def scan (f : Nat → Nat) (hit : Nat → Bool) (floor limit : Nat) : List Nat → Scan
  | [] => ⟨[], 0, 0⟩
  | x :: xs =>
    if limit ≤ floor then ⟨[], 0, 0⟩
    else
      let v := f x
      if v < limit then
        if hit x then (scan f hit floor v xs).push x
        else (scan f hit floor limit xs).skip 1
      else (scan f hit floor limit xs).skip 0

variable {f : Nat → Nat} {hit : Nat → Bool} {xs : List Nat} {floor w : Nat}

theorem scan_counts (f : Nat → Nat) (hit : Nat → Bool) (floor limit : Nat) (xs : List Nat) :
    let r := scan f hit floor limit xs
    r.keep.length ≤ r.probes ∧ r.probes ≤ r.visits ∧ r.visits ≤ xs.length := by
  induction xs generalizing limit with
  | nil => simp [scan]
  | cons x xs ih =>
    have lim := ih limit
    have next := ih (f x)
    simp only [scan, List.length_cons]
    split
    · simp
    · split
      · split <;> simp only [Scan.push, Scan.skip, List.length_cons] <;> omega
      · simp only [Scan.skip]
        omega

theorem scan_hits (f : Nat → Nat) (floor limit : Nat) (all : ∀ x ∈ xs, hit x = true) :
    (scan f hit floor limit xs).probes = (scan f hit floor limit xs).keep.length := by
  induction xs generalizing limit with
  | nil => rfl
  | cons x xs ih =>
    have tail : ∀ x ∈ xs, hit x = true := fun y hy => all y (List.mem_cons_of_mem _ hy)
    simp only [scan, all x (List.mem_cons_self ..), ↓reduceIte]
    split
    · rfl
    · split <;> simp [Scan.push, Scan.skip, ih _ tail]

theorem scan_exact (limit : Nat) (bound : ∀ x ∈ xs, floor ≤ f x) :
    (scan f hit floor limit xs).keep = records f limit (xs.filter hit) := by
  induction xs generalizing limit with
  | nil => rfl
  | cons x xs ih =>
    have tail : ∀ y ∈ xs, floor ≤ f y := fun y hy => bound y (List.mem_cons_of_mem _ hy)
    rw [scan]
    split
    next stop =>
      symm
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a mem
      have e := record_mem mem
      have := bound a (List.mem_filter.mp e.1).1
      omega
    next =>
      by_cases better : f x < limit <;> cases h : hit x <;>
        simp [better, h, records, Scan.skip, Scan.push, ih _ tail]

def probe (p : Limits) (w : Nat) (h s : Bytes) (n : Nat) : Scan :=
  scan (waves w n) (matchTest p h s n) (rounds w n) (n+1) (through (min p.window h.length))

theorem probe_exact (hw : 0 < w) (p : Limits) (h s : Bytes) (n : Nat) :
    (probe p w h s n).keep = thin w n (distances p h s n) := by
  unfold probe thin
  rw [scan_exact, filter_distances]
  intro d hd
  exact gather_rounds_le_direct (mem_through.mp hd).1 hw n

theorem probe_bounds (p : Limits) (w : Nat) (h s : Bytes) (n : Nat) :
    let r := probe p w h s n
    r.keep.length ≤ r.probes ∧ r.probes ≤ r.visits ∧ r.visits ≤ min p.window h.length := by
  simpa only [probe, through, List.length_range'] using
    scan_counts (waves w n) (matchTest p h s n) (rounds w n) (n+1) (through (min p.window h.length))

theorem hits_bound (hw : 0 < w) (p : Limits) (h s : Bytes) (n : Nat) (hn : n ≤ 258)
    (hits : ∀ d ∈ through (min p.window h.length), matchTest p h s n d = true) :
    (probe p w h s n).probes ≤ min w 32 := by
  have eq := scan_hits (waves w n) (rounds w n) (n+1) hits
  change (probe p w h s n).probes = (probe p w h s n).keep.length at eq
  rw [eq, probe_exact hw]
  exact thin_bound hw hn (fun _ mem => (mem_distances.mp mem).2.2.1)

def fused (p : Limits) (w : Nat) : Selector :=
  edges p fun h s n => (probe p w h s n).keep

theorem fused_eq (hw : 0 < w) (p : Limits) : fused p w = reduced p w := by
  unfold fused reduced
  simp only [probe_exact hw]

/-- Constant inputs are a family on which every available distance hits. -/
theorem run_hit {p : Limits} {m n d : Nat} (b : UInt8) (r : Range p d n)
    (pos : 0 < d) (avail : d ≤ m) :
    matchTest p (List.replicate m b) (List.replicate n b) n d = true := by
  have len : n ≤ m + n - (m - d) := by omega
  simp [matchTest, slice, r, pos, avail, List.replicate_append_replicate,
    Nat.min_eq_left len]

theorem run_probe_bound {p : Limits} {n : Nat} (b : UInt8) (m : Nat)
    (hw : 0 < w) (hn : n ≤ 258) (r : 0 < n ∧ p.minLength ≤ n ∧ n ≤ p.maxLength) :
    (probe p w (List.replicate m b) (List.replicate n b) n).probes ≤ min w 32 := by
  apply hits_bound hw _ _ _ _ hn
  intro d hd
  simp only [mem_through, List.length_replicate] at hd
  exact run_hit b ⟨by omega, r⟩ hd.1 (by omega)

theorem miss_cost (limit : Nat) (lo : floor < limit)
    (miss : ∀ x ∈ xs, hit x = false) (lt : ∀ x ∈ xs, f x < limit) :
    (scan f hit floor limit xs).probes = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun a ha => miss a (List.mem_cons_of_mem _ ha))
      (fun a ha => lt a (List.mem_cons_of_mem _ ha))
    simp [scan, Nat.not_le_of_lt lo, miss x (by simp), lt x (by simp), Scan.skip, tail]

theorem probe_miss_cost {p : Limits} {h s : Bytes} {n : Nat}
    (miss : ∀ x ∈ through (min p.window h.length), matchTest p h s n x = false) :
    (probe p w h s n).probes = min p.window h.length := by
  have lt : rounds w n < n + 1 := by simpa [waves] using waves_lt w n w
  simpa only [probe, through, List.length_range'] using
    miss_cost (n+1) lt miss (fun d _ => waves_lt w n d)

end RCompress.LZ
