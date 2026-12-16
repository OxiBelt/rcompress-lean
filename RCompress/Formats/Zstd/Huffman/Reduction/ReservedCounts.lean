import RCompress.Formats.Zstd.Huffman.Reduction.CountCharges

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def count (ps : Distribution) := ps.count (-1)
def debt : Nat → Nat
  | 0 => 0
  | n+1 => charge (n+1) (-1) + debt n

theorem cons (x : Int) (ps : Distribution) :
    count (x::ps) = count ps + if x = -1 then 1 else 0 := by
  simp [count,List.count_cons]

theorem reserved (ps : Distribution) (start : Nat) :
    (reserves ps start).length = count ps := by
  induction ps generalizing start with
  | nil => simp [reserves,count]
  | cons x xs ih =>
    rw [reserves_cons,List.length_append,ih,cons]
    split <;> simp <;> omega

theorem skipped (k : Nat) (ps : Distribution) :
    count (List.replicate k 0 ++ ps) = count ps := by
  simp [count,List.count_replicate]

theorem allReserved (n : Nat) :
    Fits n (List.replicate n (-1)) ∧ count (List.replicate n (-1)) = n ∧
    (putCounts n (List.replicate n (-1))).length = debt n := by
  induction n with
  | zero => simp [Fits,count,putCounts,debt]
  | succ n ih =>
    rw [List.replicate_succ,Fits,cons,putCounts,ite_eq_right (by decide : (-1 : Int) ≠ 0),
      List.length_append,debt]
    simp [charge,ih.1,ih.2.1,ih.2.2]

end RCompress.Zstd.Huffman.Reduction
