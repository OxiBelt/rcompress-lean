import RCompress.Algorithms.Checkpoint.Variable.ExactWidth
import RCompress.Algorithms.Checkpoint.Variable.AllResponses

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def marker (p : Limits) (r k : Nat) (ts : List Token) :=
  match decideAll p k ts with
  | .reject => false
  | .credit d => decide (0 < d)
  | .allow d => decide (0 < max d (residual (min r p.window) ts))

theorem emitLength (h : Bytes) (r : Nat) (ts : List Token) :
    (emit r ts (Credit.bill ts).seed h).body.length = cells r ts (Credit.bill ts).seed := by
  rw [emit]
  split
  · dsimp only
    split
    next small => simp [cells,small,keySize]
    next large =>
      rw [cells,ite_eq_right large]
      apply lengthMark
      rw [canonical,retain_length]
      omega
  · simp [absent]

theorem erased (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes)
    (no : marker p r k ts = false) : (save p r k ts h).tagged = false := by
  rw [marker] at no
  rw [save]
  cases hit : decideAll p k ts with
  | reject => rfl
  | credit d =>
    rw [hit] at no
    simp at no
    simp [no]
  | allow d =>
    rw [hit] at no
    dsimp only at no
    have low := of_decide_eq_false no
    have eq : d = 0 := by omega
    have small : residual (min r p.window) ts = 0 := by omega
    simp [emit,eq,small]

theorem exactCost (p : Limits) (r k : Nat) (ts : List Token) (h : Bytes) :
    8*(save p r k ts h).body.length + (if marker p r k ts then 1 else 0) =
      allBits p r k ts := by
  rw [save,marker,allBits]
  cases hit : decideAll p k ts with
  | reject => rfl
  | credit d =>
    simp [extra]
    split <;> split <;> omega
  | allow d =>
    dsimp only
    rw [(consequence hit).2.2,emitLength]
    simp only [bitCount,cells,bits,extra,decide_eq_true_eq]
    repeat' first | rfl | omega | split

end RCompress.LZ.Checkpoint.Variable
