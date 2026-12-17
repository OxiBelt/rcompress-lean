import RCompress.Algorithms.Checkpoint.Variable.AllResponses
import RCompress.Algorithms.Checkpoint.Variable.SuccessRank

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def candidate (p : Limits) (r k : Nat) (ts : List Token) (z : Packet) :=
  match decideAll p k ts with
  | .reject => []
  | .credit d => if z.tagged then [] else List.replicate d 0
  | .allow d => (fetch (min r p.window) ts d z).getD []

theorem fixedCanonical {g : Bytes} {ts : List Token} {r : Nat}
    (short : g.length ≤ max (Credit.bill ts).seed (residual r ts)) : canonical r ts g = g := by
  simp [canonical,retain,Nat.sub_eq_zero_of_le short]

theorem emitAgain (r : Nat) (ts : List Token) (h : Bytes) :
    let d := (Credit.bill ts).seed
    let z := emit r ts d h
    emit r ts d ((fetch r ts d z).getD []) = z := by
  intro d z
  by_cases low : d ≤ h.length
  · by_cases small : residual r ts ≤ d
    · let ys := key d r ts (canonical r ts h)
      let g := rebuild d r ts ys
      have len : g.length = d := by
        rw [show g = rebuild d r ts ys from rfl,buildSize,span]
        unfold d
        omega
      have same : canonical r ts g = g := fixedCanonical (by rw [len];exact Nat.le_max_left ..)
      have val : fetch r ts d z = some g := by
        simp [z,emit,low,small,fetch,g,ys]
      have back : key d r ts g = ys := recover (keySize ..)
      rw [val,Option.getD_some]
      simp only [z,emit,low,len,Nat.le_refl,↓reduceIte,small,same,back];rfl
    · let g := canonical r ts h
      have le : d ≤ g.length := (sizeRange low r).1
      have same : canonical r ts g = g := fixedCanonical (by
        unfold g;rw [canonical,retain_length];omega)
      have val : fetch r ts d z = some g := by
        simp [z,emit,low,small,fetch,g,markInverse]
      rw [val,Option.getD_some]
      simp [z,emit,low,le,small,same,g]
  · have miss := Nat.lt_of_not_ge low
    have pos : 0 < d := by omega
    unfold z
    rw [missing miss,Option.getD_none,emit,ite_eq_right (by simpa using Nat.not_le_of_gt pos),
      emit,ite_eq_right low]

theorem stable (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    save p r k ts (candidate p r k ts (save p r k ts h)) = save p r k ts h := by
  unfold candidate save
  cases hit : decideAll p k ts with
  | reject => rfl
  | credit d =>
    dsimp only
    by_cases small : h.length < d
    · have pos : 0 < d := by omega
      simp [small,pos]
    · simp [small]
  | allow d =>
    dsimp only
    rw [(consequence hit).2.2]
    exact emitAgain ..

end RCompress.LZ.Checkpoint.Variable
