import RCompress.Oracle.Optimal
import RCompress.Pipeline.Waves

/-!
Distances arrive nearest first. Keep a distance only when its wave count
sets a new strict minimum. The generic record pass takes a single scan of
the *provided* list. It does not charge the discovery of matching offsets.
-/
namespace RCompress.LZ

def records (f : Nat → Nat) (limit : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let v := f x
    if v < limit then x :: records f v xs else records f limit xs

variable {f : Nat → Nat} {m d n w : Nat} {xs : List Nat}

theorem record_mem (mem : d ∈ records f m xs) : d ∈ xs ∧ f d < m := by
  induction xs generalizing m with
  | nil => simp [records] at mem
  | cons a xs ih =>
    rw [records] at mem
    split at mem
    next lt =>
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨List.mem_cons_self .., lt⟩
      · have e := ih rest
        exact ⟨List.mem_cons_of_mem _ e.1, Nat.lt_trans e.2 lt⟩
    next =>
      have e := ih mem
      exact ⟨List.mem_cons_of_mem _ e.1, e.2⟩

theorem record_order (f : Nat → Nat) (m : Nat) (xs : List Nat) :
    (records f m xs).Pairwise (fun a b => f b < f a) := by
  induction xs generalizing m with
  | nil => simp [records]
  | cons a xs ih =>
    rw [records]
    split
    · exact List.pairwise_cons.mpr ⟨fun _ mem => (record_mem mem).2, ih _⟩
    · exact ih _

theorem record_cover (order : xs.Pairwise (· < ·)) (mem : d ∈ xs) (lt : f d < m) :
    ∃ e ∈ records f m xs, e ≤ d ∧ f e ≤ f d := by
  induction xs generalizing m with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨before, tail⟩ := List.pairwise_cons.mp order
    rw [records]
    split
    next better =>
      by_cases smaller : f d < f x
      · have later := (List.mem_cons.mp mem).resolve_left (by rintro rfl; omega)
        obtain ⟨e, he, le⟩ := ih tail later smaller
        exact ⟨e, List.mem_cons_of_mem _ he, le⟩
      · have near : x ≤ d := by
          rcases List.mem_cons.mp mem with rfl | after
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (before _ after)
        exact ⟨x, List.mem_cons_self .., near, by omega⟩
    next =>
      exact ih tail ((List.mem_cons.mp mem).resolve_left (by rintro rfl; omega)) lt

/-- Bound the number of records by any finite encoding of their values.
    The encoding is only a proof device and is not evaluated by records. -/
theorem record_count (key : Nat → Nat) (cap : Nat) (f : Nat → Nat) (m : Nat)
    (xs : List Nat) (bound : ∀ x ∈ xs, key x < cap)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → f x = f y) :
    (records f m xs).length ≤ cap := by
  have unique : ((records f m xs).map key).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (record_order ..)
    intro x y hx hy lt eq
    have := same x (record_mem hx).1 y (record_mem hy).1 eq
    omega
  have sub : (records f m xs).map key ⊆ List.range cap := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (bound x (record_mem hx).1)
  simpa using unique.length_le_of_subset sub

def waves (w n d : Nat) := rounds (min d w) n

theorem waves_lt (w n d : Nat) : waves w n d < n + 1 := by
  by_cases e : n = 0
  · simp [waves, rounds, e]
  · rw [waves, rounds, ite_eq_right e]
    have := Nat.div_le_self (n - 1) (min d w)
    omega

/-- A proof of the divisor bound for any split point r. Small effective
    widths are identified directly. For larger widths encode the quotient. -/
theorem wave_divisor_bound (hw : 0 < w) (n m r : Nat)
    (pos : ∀ x ∈ xs, 0 < x) :
    (records (waves w n) m xs).length ≤ r + (n-1) / (r+1) + 1 := by
  let key (x : Nat) := if min x w ≤ r then min x w - 1 else r + (n-1) / min x w
  apply record_count key
  · intro x hx
    have := pos x hx
    unfold key
    split
    · have := Nat.le_add_right r ((n-1)/(r+1))
      omega
    next big =>
      have e := Nat.div_le_div_left (a := n-1) (show r+1 ≤ min x w by omega) (by omega)
      omega
  · intro x hx y hy eq
    have px := pos x hx
    have py := pos y hy
    unfold key at eq
    unfold waves rounds
    split at eq <;> split at eq
    · rw [show min x w = min y w by omega]
    · have := Nat.le_add_right r ((n-1)/min y w)
      omega
    · have := Nat.le_add_right r ((n-1)/min x w)
      omega
    · rw [show (n-1) / min x w = (n-1) / min y w by omega]

theorem wave_width_bound (hw : 0 < w) (n m : Nat) (pos : ∀ x ∈ xs, 0 < x) :
    (records (waves w n) m xs).length ≤ w := by
  apply record_count (fun x => min x w - 1)
  · intro x _
    omega
  · intro x hx y hy eq
    have px := pos x hx
    have py := pos y hy
    unfold waves
    rw [show min x w = min y w by omega]

def thin (w n : Nat) (ds : List Nat) : List Nat :=
  records (waves w n) (n+1) ds

theorem thin_bound (hw : 0 < w) (hn : n ≤ 258) (pos : ∀ x ∈ xs, 0 < x) :
    (thin w n xs).length ≤ min w 32 := by
  have le := wave_divisor_bound hw n (n+1) 16 pos
  have width := wave_width_bound hw n (n+1) pos
  unfold thin
  omega

theorem thin_cover (order : xs.Pairwise (· < ·)) (mem : d ∈ xs) (w n : Nat) :
    ∃ e ∈ thin w n xs, e ≤ d ∧ waves w n e ≤ waves w n d :=
  record_cover order mem (waves_lt w n d)

def reduced (p : Limits) (w : Nat) : Selector :=
  edges p (fun h s n => thin w n (distances p h s n))

theorem reduced_bound {p : Limits} (hw : 0 < w) (hp : p.maxLength ≤ 258) (h s : Bytes) :
    (reduced p w h s).length ≤ 1 + min p.maxLength s.length * min w 32 := by
  apply edges_bound
  intro n _ len
  exact thin_bound hw (by omega) (fun _ mem => (mem_distances.mp mem).2.2.1)

end RCompress.LZ
