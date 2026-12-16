import RCompress.Formats.Deflate.Learned.LearnedRunSharp

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint Wave.Direct

def atWidth (fresh : Bool) (w : Nat) : Request := { query fresh with width := w }

def volume (w : Nat) (a : Carry) := a.issued*w+a.used

theorem lanes_copy {w : Nat} (wide : 0 < w) (a : Carry) (pos : 0 < a.used)
    (fit : a.used ≤ w) :
    volume w a+10+9*(w-1) ≤ volume w (Period.token w 1 a (.copy 1 10)) := by
  rw [Run.jump w wide a pos,volume,volume,Nat.add_mul]
  dsimp only
  omega

theorem lanes_lit {w : Nat} (a : Carry) (fit : a.used ≤ w) :
    volume w a+1 = volume w (Period.token w 1 a (.lit 0)) := by
  rw [volume,volume,Period.token,offer]
  split
  · dsimp only;omega
  · dsimp only;rw [Nat.succ_mul];omega

variable {w : Nat} {ts : List Token} {h out : Bytes}

theorem lanes_fold (wide : 0 < w) (valid : Expands limits h ts out) (ok : Allowed ts)
    (a : Carry) (pos : 0 < a.used) (fit : a.used ≤ w) :
    volume w a + out.length + count ts * (9*(w-1)) ≤
      volume w (Period.fold w 1 a ts) := by
  induction valid generalizing a with
  | nil => simp [Period.fold,count]
  | @cons h t ts first rest head tail ih =>
    have ⟨one,later⟩ := List.forall_mem_cons.mp ok
    have ⟨live,bound⟩ := Period.more (Expands.cons head (Expands.nil _)) wide pos fit 1
    have low := ih later (Period.token w 1 a t) live bound
    rw [Period.fold,List.foldl_cons,← Period.fold,List.length_append,head.size]
    apply Nat.le_trans _ low
    rcases one with rfl|rfl
    · rw [count,Token.size,← lanes_lit _ fit];omega
    · rw [count,Token.size,Nat.succ_mul]
      have enough := lanes_copy wide a pos fit
      omega

theorem lane_bound (wide : 0 < w) (valid : Expands limits h ts out) (ok : Allowed ts) :
    out.length + count ts * (9*(w-1)) ≤ Period.cost w 1 ts * w := by
  have lower := lanes_fold wide valid ok (Direct.start w) wide (Nat.le_refl w)
  have bound := (Period.more valid wide (a := Direct.start w) wide (Nat.le_refl _) 1).2
  have initial : volume w (Direct.start w) = w := by simp [volume,Direct.start]
  rw [initial,volume] at lower
  rw [Period.cost]
  omega

end RCompress.Deflate.Learned.Run
