import RCompress.Formats.Zstd.Joint.DenseRead

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.SIMD

/-- One threshold comparison per lane. Lane zero probes the
    first boundary after the current base. -/
def mask (p : Nat → Bool) (base stride width : Nat) :=
  (List.range width).map fun j => p (base + (j+1)*stride)

def capacity : List Nat → Nat
  | [] => 1
  | w::ws => (w+1) * capacity ws

def run (p : Nat → Bool) (base : Nat) : List Nat → Nat
  | [] => base
  | w::ws =>
    let stride := capacity ws
    let d := (mask p base stride w).countP id
    run p (base+d*stride) ws

theorem lanes (p : Nat → Bool) (base stride w : Nat) :
    (mask p base stride w).length = w := by simp [mask]

theorem live (ws : List Nat) : 0 < capacity ws := by
  induction ws with
  | nil => exact Nat.zero_lt_succ _
  | cons w ws ih => exact Nat.mul_pos (Nat.succ_pos _) ih

variable {g base s : Nat} {p : Nat → Bool}

theorem mask_count (th : ∀ k, p k ↔ k ≤ g) (inside : base ≤ g) (step : 0 < s) (w : Nat) :
    (mask p base s w).countP id = min w ((g-base)/s) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [mask,List.range_succ,List.map_append,← mask,List.countP_append,ih,
      List.map_singleton,List.countP_singleton,id]
    simp only [th]
    have eq := Nat.le_div_iff_mul_le (x := w+1) (y := g-base) step
    split <;> omega

theorem result (th : ∀ k, p k ↔ k ≤ g) (ws : List Nat)
    (inside : base ≤ g) (room : g < base + capacity ws) : run p base ws = g := by
  induction ws generalizing base with
  | nil => rw [capacity] at room;rw [run];omega
  | cons w ws ih =>
    rw [capacity] at room
    have pos := live ws
    have within : (g-base)/capacity ws < w+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    rw [run,mask_count th inside pos,Nat.min_eq_right (Nat.le_of_lt_succ within)]
    have low := Nat.mul_div_le (g-base) (capacity ws)
    have high := Nat.lt_mul_div_succ (g-base) pos
    rw [Nat.mul_succ] at high
    rw [Nat.mul_comm ((g-base)/capacity ws)]
    exact ih (by omega) (by omega)

def trace (p : Nat → Bool) (base : Nat) : List Nat → List (List Bool)
  | [] => []
  | w::ws =>
    let stride := capacity ws
    let flags := mask p base stride w
    flags :: trace p (base+flags.countP id*stride) ws

theorem work (p : Nat → Bool) (b : Nat) (ws : List Nat) :
    (trace p b ws).map List.length = ws := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => rw [trace,List.map_cons,lanes,ih]

variable {w d n : Nat} {ws : List Nat}

theorem address (room : groups w ≤ capacity ws) (fit : n < 2^40) (below : n < total w) :
    ∃ g, g < groups w ∧ Inside w g n ∧ run (probe (table w) n) 0 ws = g := by
  obtain ⟨g,live,here⟩ := exists_region below
  exact ⟨g,live,here,result (fun k => hit here live k fit) _ (Nat.zero_le _) (by omega)⟩

theorem equivalent (enough : groups w ≤ 2^d) (room : groups w ≤ capacity ws)
    (fit : n < 2^40) (below : n < total w) :
    run (probe (table w) n) 0 ws = seek (probe (table w) n) 0 d := by
  obtain ⟨g,live,here,eq⟩ := address room fit below
  exact eq.trans (region_of enough fit live here).symm

end RCompress.Zstd.Joined.Stored.Compact.Layout.SIMD
