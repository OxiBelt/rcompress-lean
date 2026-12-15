import RCompress.Algorithms.Waves.SetupBalance

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance

def gap : List Nat → Nat
  | [] => 0
  | w::ws => max (w - (ws.sum+1)) (gap ws)

def reached (ws : List Nat) (k : Nat) := loss (system ws) 3 (digits k ws)

variable {ws : List Nat} {k w : Nat}

theorem accepted (fit : w ≤ k) : reached (w::ws) k = w + reached ws (k-w) := by
  rw [reached,digits,ite_eq_left fit,system,List.map_cons,← system,
    loss_cons _ _ _ (size ..),(Binary.deficits ..).1];rfl

theorem refused (no : k < w) : reached (w::ws) k = reached ws k := by
  rw [reached,digits,ite_eq_right (Nat.not_le_of_gt no),system,List.map_cons,← system,
    loss_cons _ _ _ (size ..),(Binary.deficits ..).1]
  simp [reached]

theorem full (fits : ws.sum ≤ k) : reached ws k = ws.sum := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    rw [List.sum_cons] at fits ⊢
    rw [accepted (by omega),ih (by omega)]

theorem error (fits : k ≤ ws.sum) :
    reached ws k ≤ k ∧ k ≤ reached ws k + gap ws := by
  induction ws generalizing k with
  | nil =>
    rw [List.sum_nil] at fits
    rw [full (by simp),gap,List.sum_nil];omega
  | cons w ws ih =>
    rw [List.sum_cons] at fits
    rw [gap]
    by_cases yes : w ≤ k
    · rw [accepted yes]
      have := ih (by omega : k-w ≤ ws.sum)
      omega
    · rw [refused (by omega : k < w)]
      by_cases small : k ≤ ws.sum
      · have := ih small;omega
      · rw [full (by omega : ws.sum ≤ k)];omega

theorem sharp (ws : List Nat) : ∃ k, k ≤ ws.sum ∧ k = reached ws k + gap ws := by
  induction ws with
  | nil => exact ⟨0,Nat.le_refl _,rfl⟩
  | cons w ws ih =>
    obtain ⟨k,le,eq⟩ := ih
    rw [List.sum_cons,gap]
    by_cases high : w-(ws.sum+1) ≤ gap ws
    · refine ⟨w+k,by omega,?_⟩
      rw [Nat.max_eq_right high,accepted (Nat.le_add_right ..),Nat.add_sub_cancel_left];omega
    · refine ⟨w-1,by omega,?_⟩
      rw [refused (by omega : w-1 < w),full (by omega)];omega

theorem complete_iff : Complete ws ↔ gap ws = 0 := by
  induction ws with
  | nil => exact iff_of_true True.intro rfl
  | cons w ws ih => rw [Complete,ih,gap];omega

theorem upper (ws : List Nat) :
    worst (system ws) 3 5 (balance ws) ≤ (ws.sum+1)/2 + gap ws := by
  have low := error (show ws.sum/2 ≤ ws.sum by omega)
  have sum := conserved (size (ws.sum/2) ws)
  unfold reached at low
  unfold worst balance
  omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance

theorem biased {q : Nat} (pos : 0 < q) :
    balance [1,q,q] = [false,true,true] ∧
      worst (system [1,q,q]) 3 5 (balance [1,q,q]) = 2*q ∧
      (robust 3 5 (system [1,q,q])).peak = q+1 := by
  have first : balance [1,q,q] = [false,true,true] := by
    simp only [balance,List.sum_cons,List.sum_nil,Nat.add_zero,show (1+(q+q))/2 = q by omega,
      digits,ite_eq_left (show 1 ≤ q from pos),ite_eq_right (by omega : ¬q ≤ q-1)]
  have cheap : worst (system [1,q,q]) 3 5 [true,false,true] = q+1 := by
    simp only [worst,loss,cost,system,List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left,
      List.sum_cons,List.sum_nil,optimum,ideal,fee,Binary.unit]
    simp;omega
  refine ⟨first,?_,?_⟩
  · rw [first]
    simp [worst,loss,cost,system,optimum,ideal,fee,Binary.unit];omega
  · have good : Guarantees (system [1,q,q]) 3 5 [true,false,true] (q+1) :=
      ⟨rfl,(Setup.exact (js := system [1,q,q]) (flags := [true,false,true]) rfl
        (by decide : 3 ≤ 5)).mp (Nat.le_of_eq cheap)⟩
    have best := realizes (by decide : 3 ≤ 5) (system [1,q,q])
    have cap := (Setup.exact best.1 (by decide : 3 ≤ 5)).mpr best.2
    have need := Nat.le_trans (lower best.1) cap
    have enough := minimax (by decide) good
    simp only [List.sum_cons,List.sum_nil] at need
    omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance
