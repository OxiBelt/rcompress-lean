import RCompress.Algorithms.Waves.TransferShape

namespace RCompress.LZ.Wave.Direct.Shape

def Dominates (w cap n d e : Nat) :=
  ∀ i, 0 < i → i ≤ w → Better (act w cap n d i) (act w cap n e i)

def ends (w cap n d e : Nat) : Nat × Nat :=
  if min w e ≤ min w d then (max 1 (cut w cap n e),w)
  else (1,cut w cap n d+1)

def check (w cap n d e : Nat) : Bool :=
  let pair := ends w cap n d e
  let test := fun i => decide (Better (act w cap n d i) (act w cap n e i))
  test pair.1 && test pair.2

variable {w cap n d e i j : Nat}

theorem level (wide : 0 < w) (pos : 0 < d) (lo : 0 < i) (hi : 0 < j)
    (same : i ≤ cut w cap n d ↔ j ≤ cut w cap n d) :
    (act w cap n d i).issued = (act w cap n d j).issued := by
  rw [charges wide pos lo,charges wide pos hi]
  split <;> split <;> first | rfl | omega

theorem tests (wide : 0 < w) :
    let q := ends w cap n d e
    0 < q.1 ∧ q.1 ≤ w ∧ 0 < q.2 ∧ q.2 ≤ w := by
  have a := range wide cap n d
  have b := range wide cap n e
  simp only [ends];split <;> dsimp only <;> omega

theorem exact (wide : 0 < w) (len : 0 < n) (one : 0 < d) (two : 0 < e) :
    check w cap n d e ↔ Dominates w cap n d e := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · unfold ends
    split
    next larger =>
      rintro ⟨first,last⟩ i live fit
      have r := range wide cap n e
      by_cases low : i ≤ cut w cap n e
      · have toward : i ≤ max 1 (cut w cap n e) := by omega
        exact fromEnd wide one len larger live toward (level wide two live
          (by omega) (by omega)) first
      · exact fromEnd wide one len larger live fit (level wide two live wide (by omega)) last
    next smaller =>
      rintro ⟨first,last⟩ i live fit
      have le := Nat.le_of_not_ge smaller
      by_cases low : i ≤ cut w cap n d
      · exact fromStart wide two len le Nat.zero_lt_one live (level wide one Nat.zero_lt_one
          live (by omega)) first
      · have after : cut w cap n d+1 ≤ i := by omega
        exact fromStart wide two len le (Nat.succ_pos _) after (level wide one
          (Nat.succ_pos _) live (by omega)) last
  · intro all
    have ⟨a,b,c,d⟩ := tests (d := d) (e := e) (cap := cap) (n := n) wide
    exact ⟨all _ a b,all _ c d⟩

theorem enough (wide : 0 < w) (two : 0 < e)
    (le : Reaches w cap n d e) : Dominates w cap n d e := by
  intro i _ _
  have active := Period.positive wide two cap
  exact send_order (n := n) _ active le.1 le.2

end RCompress.LZ.Wave.Direct.Shape

namespace RCompress.LZ.Wave.Direct.Shape

theorem notJustClosed :
    let x := act 8 8 8 4
    let y := act 8 8 8 5
    Better (x 8) (y 8) ∧ ¬ Better (x 1) (y 1) ∧ check 8 8 8 4 5 = false := by
  dsimp only
  decide +kernel

end RCompress.LZ.Wave.Direct.Shape
