import RCompress.Cost.BurstFloor
import RCompress.Spec.DelayedInput

namespace RCompress.Brotli.Encode.Optimal.Burst.Work
open LZ

def spare := Item.mk [] 70
def stopped := grow (grow (grow (Cache.initial {})))

theorem filled (n : Nat) :
    ordinary {} stopped (List.replicate n spare) = 14*n ∧
      menuCost (List.replicate n spare) = 2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have each : scalar {} stopped spare = 14 := by decide +kernel
    have fixed : grow stopped = stopped := rfl
    have menuEach : (menu spare).length = 2 := by decide +kernel
    rw [List.replicate_succ,ordinary,each,fixed]
    simp only [menuCost,List.map_cons,List.sum_cons,menuEach] at ih ⊢;omega

theorem attained (n : Nat) :
    ordinary {} (Cache.initial {}) (sample (n+5)) = 44 + 14*n ∧
      factored {} {} (sample (n+5)) = 33 + 2*n := by
  have a := filled n
  change 2+(5+(9+(14+(14+ordinary {} stopped (List.replicate n spare))))) = 44 + 14*n ∧
       23 + (2+(2+(2+(2+(2+menuCost (List.replicate n spare)))))) = 33+2*n
  omega

theorem fillTail (n m : Nat) (lo : 4 ≤ m) :
    Meaning (limits 16 2) (Late.repeated m) (segment 4 (List.replicate n spare))
      (Late.repeated (70*n)) := by
  induction n generalizing m with
  | zero => exact .nil _
  | succ n ih =>
    have previous := Late.repeats (by decide : 0 < 4) lo 70
    have step : Copy (Late.repeated m ++ []) 4 (Late.repeated 70) := by simpa
    have valid : Range (limits 16 2) 4 70 := by decide
    have ok := ih (m+70) (by omega)
    rw [← Late.combine] at ok
    have made := Meaning.copy valid rfl step (by rw [List.append_nil];exact ok :
      Meaning (limits 16 2) (Late.repeated m ++ [] ++ Late.repeated 70)
        (segment 4 (List.replicate n spare)) (Late.repeated (70*n)))
    rw [List.nil_append,Late.combine,show 70+70*n = 70*(n+1) by omega] at made
    rw [List.replicate_succ];exact made

theorem actual (n : Nat) :
    Meaning (limits 16 2) [] (segment 4 (sample (n+1))) (Late.repeated (4+70*(n+1))) := by
  have first : Copy ([] ++ Late.repeated 4) 4 (Late.repeated 70) :=
    Late.repeats (by decide) (by decide) _
  have made := Meaning.copy (p := limits 16 2) (by decide) rfl first (fillTail n 74 (by decide))
  rw [Late.combine,Late.combine,show 4+(70+70*n) = 4+70*(n+1) by omega] at made
  exact made

end RCompress.Brotli.Encode.Optimal.Burst.Work
