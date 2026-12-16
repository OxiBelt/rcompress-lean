import RCompress.Formats.Deflate.Learned.LearnedRunIssues

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint Wave.Direct

variable {ts : List Token} {w : Nat} {h out : Bytes}

theorem extend (valid : Expands limits h ts out) (ok : Allowed ts)
    (a : Carry) (pos : 0 < a.used) (room : a.used+out.length ≤ w) :
    (Period.fold w 1 a ts).issued = a.issued+10*count ts := by
  induction valid generalizing a with
  | nil => rfl
  | @cons h t ts one rest head later ih =>
    have ⟨allowed,tail⟩ := List.forall_mem_cons.mp ok
    have small := head.size
    rw [List.length_append] at room
    rw [Period.fold,List.foldl_cons,← Period.fold]
    rcases allowed with rfl|rfl
    · change one.length = 1 at small
      rw [count,Period.token,offer,ite_eq_left (by omega : a.used < w)]
      exact ih tail ⟨a.issued,a.used+1⟩ (Nat.succ_pos _) (by dsimp only;omega)
    · rw [count,jump w (by omega) a pos,ih tail _ (Nat.succ_pos 0) (by dsimp only;omega)]
      dsimp only
      omega

def seed : Token → Nat
  | .lit _ => 1
  | .copy _ _ => 0

theorem position {t : Token} (valid : Expands limits h (t::ts) out)
    (ok : Allowed (t::ts)) (room : out.length ≤ w) :
    Period.cost w 1 (t::ts) = seed t+10*count (t::ts) := by
  obtain ⟨first,rest,step,more,rfl⟩ := expands_cons.mp valid
  have ⟨head,tail⟩ := List.forall_mem_cons.mp ok
  have len := step.positive
  rw [List.length_append] at room
  have wide : 0 < w := by omega
  rw [Period.cost,Period.fold,List.foldl_cons,← Period.fold]
  rcases head with rfl|rfl
  · rw [seed,count,Period.token,offer,ite_eq_right (show ¬(start w).used < w from Nat.lt_irrefl _)]
    exact extend more tail ⟨1,1⟩ (Nat.succ_pos 0) (by dsimp only;omega)
  · rw [seed,count,jump w wide (start w) wide,
      extend more tail _ (Nat.succ_pos 0) (by dsimp only;omega)]
    simp only [Direct.start]
    omega

end RCompress.Deflate.Learned.Run
