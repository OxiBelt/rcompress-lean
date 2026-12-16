import RCompress.Formats.Zstd.Huffman.Reduction.TailNormal

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem leading {m r : Nat} (pos : r < m) :
    (putCounts m (arrange m r 0)).length = charge m (↑(m-r)) + debt r := by
  rw [first _ _ pos,putCounts,ite_eq_right (by omega : (↑(m-r) : Int) ≠ 0),
    List.length_append,Int.natAbs_natCast,Nat.sub_sub_self (Nat.le_of_lt pos),(allReserved r).2.2]
  rfl

theorem compressTail {m : Nat} {ps : Distribution} {bs : Bits} (ok : Counts m ps bs) :
    ∃ k ≤ count ps, (putCounts m (arrange m (count ps) k)).length ≤ bs.length := by
  induction ok with
  | done =>
    exact ⟨0,Nat.zero_le _,by rw [show count [] = 0 by rfl,only,(allReserved 0).2.2];exact Nat.le_refl _⟩
  | @skip _ extra a b c ps _ _ _ _ ih =>
    obtain ⟨i,le,bound⟩ := ih
    rw [skipped,List.length_append]
    exact ⟨i,le,by omega⟩
  | @nonzero n x a b ps pos ne code rest ih =>
    rw [cons,List.length_append,numeric code]
    by_cases minus : FSE.frequency x = -1
    · obtain ⟨i,le,bound⟩ := ih
      rw [minus,ite_eq_left rfl]
      cases n with
      | zero => contradiction
      | succ n =>
        refine ⟨i+1,by omega,?_⟩
        rw [step,putCounts,ite_eq_right (by decide : (-1 : Int) ≠ 0),List.length_append]
        rw [minus] at bound
        exact Nat.add_le_add_left bound _
    · have mass := frequency_bound n x pos code.1 ne
      obtain ⟨small,_,low,paid⟩ := unavoidable rest
      rw [ite_eq_right minus,Nat.add_zero]
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [leading (by omega)]
      by_cases exact : count ps = n-(FSE.frequency x).natAbs
      · have eq : (↑(n-count ps) : Int) = FSE.frequency x := by
          have gt : 0 < FSE.frequency x := by simp [FSE.frequency] at *;omega
          omega
        rw [eq]
        omega
      have := (paid (by omega)).2
      have := spreadOne n (↑(n-count ps)) (FSE.frequency x)
      omega

theorem compact {m : Nat} {ps : Distribution} {bs : Bits} (h : Counts m ps bs) :
    ∃ k ≤ count ps, let qs := arrange m (count ps) k
    Fits m qs ∧ count qs = count ps ∧ qs.length ≤ ps.length ∧
      (putCounts m qs).length ≤ bs.length := by
  obtain ⟨k,le,price⟩ := compressTail h
  obtain ⟨cap,low,_,extra⟩ := unavoidable h
  have ok := valid le cap
  refine ⟨k,le,ok.1,ok.2,?_,price⟩
  rw [size le]
  split <;> omega

end RCompress.Zstd.Huffman.Reduction
