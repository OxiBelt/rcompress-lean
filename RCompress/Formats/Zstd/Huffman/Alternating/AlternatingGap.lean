import RCompress.Formats.Zstd.Huffman.Alternating.LowestStates

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

variable {t : Table} {i j a b : Nat} {bs cs : Bits} {ws : List Nat}

/-- Terminal-state search cannot save an update bit for a fixed table
    and fixed symbols. Ties preserve both starting-state orders. -/
theorem gap (rival : Dual t a b cs ws) (ready : ∀ x ∈ ws, t.Layout x)
    (writer : encodeDual t ws = some (i,j,bs)) :
    bs.length + penalty i a + penalty j b ≤ cs.length := by
  induction rival generalizing i j bs with
  | final l r _ =>
    obtain ⟨rfl,h,k⟩ := lastTwo l r writer
    simp [h,k]
  | next edge tail ih =>
    obtain ⟨head,later⟩ := List.forall_mem_cons.mp ready
    obtain ⟨k,rest,code,emit,step,rfl⟩ := unwind (length tail) writer
    have back := ih later emit
    have now := Table.gap head step edge
    rw [List.length_append,List.length_append]
    omega

theorem tie (rival : Dual t a b cs ws) (ready : ∀ x ∈ ws, t.Layout x)
    (writer : encodeDual t ws = some (i,j,bs)) (same : bs.length = cs.length) :
    i ≤ a ∧ j ≤ b := by
  have := gap rival ready writer
  unfold penalty at this
  split at this <;> split at this <;> omega

/-- The only possible additional update charge is one bit per column,
    plus the unconsumed bits left at termination. -/
theorem reverseGap (rival : Dual t a b cs ws) (ready : ∀ x ∈ ws, t.Layout x)
    (writer : encodeDual t ws = some (i,j,bs)) :
    cs.length + penalty a i + penalty b j ≤ bs.length+1+t.log := by
  induction rival generalizing i j bs with
  | @final x y c d bits l r stop =>
    obtain ⟨rfl,_,_⟩ := lastTwo l r writer
    have mem := Table.source_mem (sym := c.symbol) (b := c.interval) l
    obtain ⟨k,p⟩ := List.mem_iff_getElem?.mp mem
    have hi := (List.getElem?_eq_some_iff.mp p).choose
    have eq := (ready c.symbol List.mem_cons_self).2.2 k hi _ p
    rw [l] at eq
    have val := congrArg Cell.interval (Option.some.inj eq)
    simp only at val
    rw [val,Split.span] at stop
    have h := ready c.symbol List.mem_cons_self
    have lower := (Nat.log2_lt (Nat.ne_of_gt h.1)).mpr h.2.1
    have le : (t.split c.symbol).log + 1 ≤ t.log := by
      simp only [Table.split,Split.normalized]
      omega
    have := penalty_le x i
    have := penalty_le y j
    split at stop <;> simp only at stop <;> omega
  | next edge tail ih =>
    obtain ⟨head,later⟩ := List.forall_mem_cons.mp ready
    obtain ⟨k,rest,code,emit,step,rfl⟩ := unwind (length tail) writer
    have back := ih later emit
    have now := Table.gap head edge step
    rw [List.length_append,List.length_append]
    omega

end RCompress.Zstd.Huffman.Alternating
