import RCompress.Algorithms.Waves.SetupExplosion

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance
open Binary

def system (weights : List Nat) := weights.map unit

/-- Include a weight in the first coordinate whenever it fits. -/
def digits (target : Nat) : List Nat → List Bool
  | [] => []
  | w::ws =>
    if w ≤ target then false::digits (target-w) ws
    else true::digits target ws

def Complete : List Nat → Prop
  | [] => True
  | w::ws => w ≤ ws.sum+1 ∧ Complete ws

def balance (ws : List Nat) := digits (ws.sum/2) ws

variable {ws : List Nat} {target : Nat} {fs : List Bool}

theorem size (target : Nat) (ws : List Nat) :
    (digits target ws).length = (system ws).length := by
  induction ws generalizing target with
  | nil => rfl
  | cons w ws ih =>
    rw [digits,system,List.map_cons,List.length_cons,← system]
    split <;> rw [List.length_cons,ih]

theorem conserved (fit : fs.length = (system ws).length) :
    loss (system ws) 3 fs + loss (system ws) 5 fs = ws.sum := by
  induction ws generalizing fs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (show fs.length = 0 from fit)
    rfl
  | cons w ws ih =>
    cases fs with
    | nil => contradiction
    | cons r rs =>
      have len : rs.length = (system ws).length := Nat.succ.inj fit
      have eq := ih len
      rw [system,List.map_cons,← system,loss_cons _ _ _ len,loss_cons _ _ _ len,
        (deficits ..).1,(deficits ..).2,List.sum_cons]
      split <;> omega

theorem exact (ok : Complete ws) (le : target ≤ ws.sum) :
    loss (system ws) 3 (digits target ws) = target := by
  induction ws generalizing target with
  | nil => exact Nat.eq_zero_of_le_zero le |>.symm
  | cons w ws ih =>
    rw [Complete] at ok
    rw [List.sum_cons] at le
    rw [digits,system,List.map_cons,← system]
    split
    next enough =>
      rw [loss_cons _ _ _ (size ..),(deficits ..).1,ih ok.2 (by omega)]
      simp [Nat.add_sub_cancel' enough]
    next no =>
      have bound := ok.1
      rw [loss_cons _ _ _ (size ..),(deficits ..).1,ih ok.2 (by omega)]
      simp

theorem spectrum {a b : Nat} (ok : Complete ws) :
    (a,b) ∈ points (system ws) 3 5 ↔ a+b = ws.sum := by
  rw [optimal_points]
  constructor
  · rintro ⟨⟨fs,fit,rfl,rfl⟩,_⟩
    exact conserved fit
  · intro target
    have left := exact ok (by omega : a ≤ ws.sum)
    have sum := conserved (size a ws)
    refine ⟨⟨_,size a ws,left,by omega⟩,?_⟩
    rintro x y ⟨r,fit,rfl,rfl⟩ h k
    have := conserved fit
    omega

theorem lower (fit : fs.length = (system ws).length) :
    (ws.sum+1)/2 ≤ worst (system ws) 3 5 fs := by
  have := conserved fit
  unfold worst;omega

theorem balanced (ok : Complete ws) :
    worst (system ws) 3 5 (balance ws) = (ws.sum+1)/2 := by
  have l := exact ok (show ws.sum/2 ≤ ws.sum by omega)
  have eq := conserved (size (ws.sum/2) ws)
  unfold worst balance;omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance
open Binary

def powers : Nat → List Nat
  | 0 => []
  | n+1 => (2^n)::powers n

theorem binary (n : Nat) :
    Complete (powers n) ∧ (powers n).sum+1 = 2^n ∧ system (powers n) = data n := by
  induction n with
  | zero => exact ⟨True.intro,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨ok,sum,eq⟩ := ih
    rw [powers,Complete,List.sum_cons,system,List.map_cons,← system,eq,data,Nat.pow_succ]
    exact ⟨⟨Nat.le_of_eq sum.symm,ok⟩,by omega,rfl⟩

theorem guarantee {ws : List Nat} (ok : Complete ws) :
    Guarantees (system ws) 3 5 (balance ws) ((ws.sum+1)/2) := by
  have fit : (balance ws).length = (system ws).length := size ..
  exact ⟨fit,(Setup.exact fit (by decide : 3 ≤ 5)).mp (Nat.le_of_eq (balanced ok))⟩

theorem minimax_eq {ws : List Nat} (ok : Complete ws) :
    (robust 3 5 (system ws)).peak = (ws.sum+1)/2 := by
  have best := realizes (by decide : 3 ≤ 5) (system ws)
  have cap := (Setup.exact best.1 (by decide : 3 ≤ 5)).mpr best.2
  exact Nat.le_antisymm (minimax (by decide) (guarantee ok)) (Nat.le_trans (lower best.1) cap)

theorem binary_cost (n : Nat) :
    worst (data n) 3 5 (balance (powers n)) = 2^n/2 ∧
      (robust 3 5 (data n)).peak = 2^n/2 := by
  obtain ⟨ok,sum,eq⟩ := binary n
  rw [← eq,balanced ok,minimax_eq ok,sum]
  exact ⟨rfl,rfl⟩

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance
