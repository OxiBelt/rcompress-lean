import RCompress.Algorithms.Waves.SetupApproximation

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance
open Binary

def place : List Nat → Mix
  | [] => ⟨0,0,[]⟩
  | w::ws =>
    let z := place ws
    add (unit w) 3 5 (decide (z.last < z.first)) z

def largest : List Nat → Nat
  | [] => 0
  | w::ws => max w (largest ws)

theorem real (ws : List Nat) : Real (system ws) 3 5 (place ws) := by
  induction ws with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w ws ih => exact valid_add ih _ _

theorem heavy {ws : List Nat} {fs : List Bool} (fit : fs.length = (system ws).length) :
    largest ws ≤ worst (system ws) 3 5 fs := by
  induction ws generalizing fs with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    cases fs with
    | nil => contradiction
    | cons r rs =>
      have size : rs.length = (system ws).length := Nat.succ.inj fit
      have low := ih size
      unfold worst at low ⊢
      rw [largest,system,List.map_cons,← system,loss_cons _ _ _ size,loss_cons _ _ _ size,
        (deficits ..).1,(deficits ..).2]
      split <;> omega

theorem difference (ws : List Nat) :
    (place ws).first ≤ (place ws).last + largest ws ∧
    (place ws).last ≤ (place ws).first + largest ws := by
  induction ws with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons w ws ih =>
    simp only [place,add,largest,(deficits ..).1,(deficits ..).2,decide_eq_true_eq]
    split <;> omega

theorem estimate (ws : List Nat) :
    2*(place ws).peak ≤ ws.sum + largest ws := by
  have ⟨fit,left,right⟩ := real ws
  have sum := conserved fit
  have := difference ws
  unfold Mix.peak;omega

theorem ratio {ws : List Nat} {fs : List Bool} (fit : fs.length = (system ws).length) :
    2*(place ws).peak ≤ 3*worst (system ws) 3 5 fs := by
  have top := estimate ws
  have avg := lower fit
  have one := heavy fit
  omega

theorem approximation (ws : List Nat) :
    2*(place ws).peak ≤ 3*(robust 3 5 (system ws)).peak := by
  have ⟨fit,eq,yes⟩ := (frontier 3 5 (system ws)).valid _ (chosen ..)
  unfold Mix.peak
  rw [eq,yes]
  exact ratio fit

theorem sharpRatio : (place [2,1,1]).peak = 3 ∧
    (robust 3 5 (system [2,1,1])).peak = 2 := by decide +kernel

/-- Both strategies take linear work. Retain a cheaper result,
    preserving the stronger guarantee on complete systems. -/
def hybrid (ws : List Nat) :=
  let a := balance ws
  let b := place ws
  if worst (system ws) 3 5 a ≤ b.peak then a else b.flags

theorem combine (ws : List Nat) :
    let fs := hybrid ws
    fs.length = ws.length ∧
    worst (system ws) 3 5 fs ≤ (ws.sum+1)/2 + gap ws ∧
    2*worst (system ws) 3 5 fs ≤ 3*(robust 3 5 (system ws)).peak := by
  have ⟨fit,l,r⟩ := real ws
  have eq : worst (system ws) 3 5 (place ws).flags = (place ws).peak := by
    rw [Mix.peak,l,r];rfl
  have len : (balance ws).length = (system ws).length := size ..
  have length : (system ws).length = ws.length := by simp [system]
  have low := upper ws
  have high := approximation ws
  dsimp only [hybrid];split <;> omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Balance
