import RCompress.Formats.Zstd.Joint.ParallelAddress

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.SIMD.Optimal

/-- A feasible list has exactly the allowed number of rounds.
    Zero-width rounds model unused depth. -/
def Fits (k d m : Nat) (ws : List Nat) :=
  ws.length = d ∧ ws.sum ≤ m ∧ ∀ w ∈ ws, w ≤ k

def select (f : Nat → List Nat) : Nat → List Nat
  | 0 => f 0
  | j+1 =>
    let a := select f j
    let b := f (j+1)
    if capacity a < capacity b then b else a

theorem choice (f : Nat → List Nat) (j : Nat) :
    (∃ i ≤ j, select f j = f i) ∧
      ∀ i ≤ j, capacity (f i) ≤ capacity (select f j) := by
  induction j with
  | zero =>
    refine ⟨⟨0,Nat.le_refl _,rfl⟩,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi];exact Nat.le_refl _
  | succ j ih =>
    obtain ⟨⟨w,low,eq⟩,wins⟩ := ih
    rw [select]
    split
    next improved =>
      refine ⟨⟨_,Nat.le_refl _,rfl⟩,fun i le => ?_⟩
      rcases Nat.eq_or_lt_of_le le with same|lt
      · rw [same];exact Nat.le_refl _
      · exact Nat.le_trans (wins _ (Nat.le_of_lt_succ lt)) (Nat.le_of_lt improved)
    next earlier =>
      refine ⟨⟨_,Nat.le_succ_of_le low,eq⟩,fun i le => ?_⟩
      rcases Nat.eq_or_lt_of_le le with same|lt
      · rw [same];omega
      · exact wins _ (Nat.le_of_lt_succ lt)

/-- One array layer for each remaining round budget. -/
def layer (k total : Nat) : Nat → Array (List Nat)
  | 0 => #[]
  | d+1 =>
    let previous := layer k total d
    Array.ofFn fun j : Fin (total+1) =>
      select (fun w => w :: previous[j.val-w]?.getD []) (min k j.val)

def plan (k total d m : Nat) := (layer k total d)[m]?.getD []

variable {k d m total w : Nat}

theorem recurrence (k d : Nat) (within : m ≤ total) : plan k total (d+1) m =
    select (fun j => j :: plan k total d (m-j)) (min k m) := by
  rw [plan,layer,Array.getElem?_ofFn,dite_eq_left (Nat.lt_succ_of_le within)]
  rfl

theorem feasible (k d : Nat) (within : m ≤ total) : Fits k d m (plan k total d m) := by
  induction d generalizing m with
  | zero => simp [plan,layer,Fits]
  | succ d ih =>
    rw [recurrence k d within]
    obtain ⟨j,le,eq⟩ := (choice (fun j => j::plan k total d (m-j)) (min k m)).1
    have ⟨depth,budget,each⟩ := ih (m := m-j) (by omega)
    rw [eq]
    simp only [Fits,List.length_cons,List.sum_cons,List.forall_mem_cons]
    exact ⟨by omega,by omega,by omega,each⟩

theorem step (k d : Nat) (within : m ≤ total) (lane : w ≤ k) (fits : w ≤ m) :
    (w+1)*capacity (plan k total d (m-w)) ≤ capacity (plan k total (d+1) m) := by
  rw [recurrence _ _ within]
  exact (choice (fun j => j::plan k total d (m-j)) (min k m)).2 w
    (Nat.le_min.mpr ⟨lane,fits⟩)

theorem best (within : m ≤ total) {ws : List Nat} (ok : Fits k d m ws) :
    capacity ws ≤ capacity (plan k total d m) := by
  induction ws generalizing d m with
  | nil => exact live _
  | cons w ws ih =>
    have ⟨depth,work,every⟩ := ok
    rw [List.sum_cons] at work
    rw [List.forall_mem_cons] at every
    subst d
    rw [capacity,List.length_cons]
    have lower := ih (m := m-w) (d := ws.length) (by omega) ⟨rfl,by omega,every.2⟩
    exact Nat.le_trans (Nat.mul_le_mul_left _ lower) (step _ _ within every.1 (by omega))

end RCompress.Zstd.Joined.Stored.Compact.Layout.SIMD.Optimal
