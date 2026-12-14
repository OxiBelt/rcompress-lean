import RCompress.Algorithms.KnownEnd

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

def End.rank (e : End) :=
  if e.k = 0 then 0 else if e.width = 0 then 2*(e.k-1) + e.prior.toNat
  else if e.k = 1 then 9 else 10+3*(e.k-2)+(e.width-1)

def decode (i : Nat) : End :=
  if i = 0 then ⟨0,false,0⟩
  else if i < 9 then ⟨i/2+1,decide (i%2 = 1),0⟩
  else if i = 9 then ⟨1,true,1⟩
  else
    let k := 2+(i-10)/3
    ⟨k,decide (k ≠ 5),1+(i-10)%3⟩

def allowed (e : End) : Bool :=
  (1 ≤ e.k && e.k ≤ 5 && e.width ≤ 3) &&
  (e.k != 1 || e.prior) && (e.k != 5 || !e.prior) &&
  (e.width == 0 || e.k == 5 || e.prior)

def valid (e : End) :=
  if allowed e then decide (e.finish.rank < 22 ∧ decode e.finish.rank = e.finish)
  else true

theorem tiny : (List.range 6).all (fun k => (List.range 4).all fun w =>
    [true,false].all fun b => valid ⟨k,b,w⟩) := by decide +kernel

theorem ranked {s : Meter} (ok : Form s) (low : ¬ strong s) (p : Nat) :
    (stop s p).rank < 22 ∧ decode (stop s p).rank = stop s p := by
  rw [stop,rawEnd]
  split
  next yes =>
    have h := window ok low
    have limit := bound ok low p
    have cap := ok.high
    have go : allowed ⟨horizon s,has s,allowance s p⟩ := by
      rw [criteria] at low
      have allowedHit : allowance s p ≠ 0 → s.sum+7*horizon s ≤ 87 := by
        simp only [allowance];split <;> omega
      by_cases b : 9 ≤ s.n ∨ s.sum < 10*s.n <;> simp [allowed,has,b] <;>
        unfold horizon at * <;> omega
    have sample := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp tiny _ (List.mem_range.mpr (by omega : horizon s < 6))) _
      (List.mem_range.mpr (by omega : allowance s p < 4))) (has s) (by cases has s <;> simp)
    rw [valid,ite_eq_left go] at sample
    exact of_decide_eq_true sample
  next => decide

end RCompress.Deflate.Screen.Residual.Known
