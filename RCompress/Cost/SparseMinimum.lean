import RCompress.Cost.SparsePrice

namespace RCompress.Zstd.FSE.Sparse
open Huffman PrefixCode Wire

theorem zerosEq {b : Bits} {k : Nat} (ok : ZeroRun k b) :
    b.length = 2*(k/3+1) := by
  induction ok with
  | last lt field => rw [field.1];omega
  | next field _ ih => rw [List.length_append,field.1];omega

theorem peel_more (extra : Nat) (ps : Distribution) :
    peel (List.replicate extra 0 ++ ps) = ((peel ps).1+extra,(peel ps).2) := by
  induction extra with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,peel,ih,Nat.add_assoc]

theorem headSkips (n : Nat) (ps : Distribution) :
    2*(((peel ps).1+2)/3) + (putCounts n (peel ps).2).length ≤ (putCounts n ps).length := by
  cases ps with
  | nil => simp [peel]
  | cons x ps =>
    by_cases eq : x = 0
    · subst x
      rw [putCounts.eq_def n (0::ps)]
      simp only [peel,↓reduceIte,List.length_append,skip]
      omega
    · simp [peel,eq]

theorem group (extra n : Nat) (ps : Distribution) :
    (putCounts n (List.replicate (extra+1) 0 ++ ps)).length ≤
      (putBound (n+1) 1).length + 2*(extra/3+1) + (putCounts n ps).length := by
  rw [List.replicate_succ,List.cons_append,putCounts,ite_eq_left rfl,peel_more]
  simp only [List.length_append,skip]
  have := headSkips n ps
  omega

/-- The decoder grammar also admits split zero runs. Grouping a maximal
    run is never longer. -/
theorem countBound {n : Nat} {ps : Distribution} {data : Bits} (ok : Counts n ps data) :
    (putCounts n ps).length ≤ data.length := by
  induction ok with
  | done => rw [putCounts];exact Nat.le_refl _
  | @nonzero n x a b ps _ ne code _ ih =>
    have value : (FSE.frequency x+1).toNat = x := by simp [FSE.frequency]
    have live : FSE.frequency x ≠ 0 := by simp [FSE.frequency];omega
    rw [putCounts,ite_eq_right live,value,(bounded_encoding (Nat.zero_lt_succ _)).mp code |>.2,
        List.length_append,List.length_append]
    exact Nat.add_le_add_left ih _
  | @skip n extra a b c ps _ first zeros _ ih =>
    have le := group extra n ps
    rw [List.length_append,List.length_append,
      ((bounded_encoding (Nat.zero_lt_succ _)).mp first).2,zerosEq zeros]
    exact Nat.le_trans le (Nat.add_le_add_left ih _)

theorem smallest {m k : Nat} {s : Description} {xs : Bytes} (ok : DescriptionSpec m k s xs) :
    s.bytes.length ≤ xs.length := by
  obtain ⟨first,counts,_,head,_,_,_,_,body,_,eq⟩ := ok
  have size := congrArg List.length eq
  rw [unpack_length,List.length_append,List.length_append,head.1] at size
  have lower := countBound body
  rw [Description.bytes,pack_length,List.length_append,low_length]
  omega

end RCompress.Zstd.FSE.Sparse
