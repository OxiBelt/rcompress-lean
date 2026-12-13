import RCompress.Cost.HoleBudget

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

variable {ds xs ys : List Nat} {s : Nat} {ops : List Op} {a : Alphabet}

theorem charge_subset (f : Nat → Nat) (unique : ys.Nodup) (sub : ys ⊆ xs) :
    (ys.map f).sum ≤ (xs.map f).sum := by
  induction ys generalizing xs with
  | nil => exact Nat.zero_le _
  | cons i ys ih =>
    obtain ⟨diff,tail⟩ := List.nodup_cons.mp unique
    have found : i ∈ xs := sub (List.mem_cons_self ..)
    have rest : ys ⊆ xs.erase i := by
      intro j mem
      have distinct : j ≠ i := fun eq => diff (eq ▸ mem)
      exact (List.mem_erase_of_ne distinct).mpr (sub (List.mem_cons_of_mem _ mem))
    rw [((List.perm_cons_erase found).map f).sum_nat,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    exact Nat.add_le_add_left (ih tail rest) _

def extra (a : Alphabet) (s : Nat) := (a.word s).length - 1 + extraBits s

theorem debit (on : Supported (.regular a) ops) :
    (Run.encode (.regular a) ops).length =
      ops.length + ((ops.map Op.symbol).map (extra a)).sum := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    change (op.wire _ ++ Run.encode _ ops).length = _
    have pos : 0 < (a.word op.symbol).length := a.progress head
    rw [List.length_append,ih tail,Op.wire,List.length_append,low_length,List.length_cons,
      List.map_cons,List.map_cons,List.sum_cons,extra]
    change (a.word op.symbol).length + _ + _ = _
    omega

theorem obligatory (ok : ∀ i ∈ ys, 0 < (a.word i).length) :
    2*ys.length + (ys.map extraBits).sum ≤
      (ys.map (fun i => FlatCost.penalty (a.word i).length)).sum + (ys.map (extra a)).sum := by
  induction ys with
  | nil => simp
  | cons i ys ih =>
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp ok
    have := ih tail
    have cost := FlatCost.letter pos (by decide : 0 < 1)
    rw [Nat.mul_one] at cost
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    rw [extra]
    omega

/-- Each distinct used command forces at least two extra bits
    across the two stages. Its auxiliary width need not be known. -/
theorem premium (len : s+xs.length ≤ 18)
    (built : complete 5 (placeLengths (List.replicate s 0 ++ xs)) = some (.regular a))
    (on : Supported (.regular a) ops) (unique : ys.Nodup) (sub : ys ⊆ ops.map Op.symbol) :
    2*xs.length + ops.length + 2*ys.length + (ys.map extraBits).sum ≤
      (fields xs).length + (Run.encode (.regular a) ops).length := by
  have live i (inside : i ∈ ys) : 0 < (a.word i).length := by
    obtain ⟨op,m,rfl⟩ := List.mem_map.mp (sub inside)
    exact a.progress (on _ m)
  have need := obligatory live
  have spent := charge_subset (extra a) unique sub
  rw [debit on,(FlatCost.charge xs).1]
  obtain ⟨fit,_,eq⟩ := complete_inv built
  cases eq
  let ds := placeLengths (List.replicate s 0 ++ xs)
  have widthEq (i : Nat) : ((fastBook .shorterFirst ds fit).word i).length = width ds i :=
    book_size ..
  have extent : ds.length = 18 := by simp [ds,placeLengths]
  have part : ys ⊆ List.range 18 := by
    intro i m
    have pos := live i m
    rw [widthEq] at pos
    exact List.mem_range.mpr (by simpa [extent] using width_pos pos)
  have cost := charge_subset (fun i => FlatCost.penalty (width ds i)) unique part
  have e := Aux.padded (Nat.le_of_eq extent)
  rw [extent,Nat.sub_self,List.replicate_zero,List.append_nil] at e
  have exact : ((List.range 18).map (fun i => FlatCost.penalty (width ds i))).sum =
      FlatCost.above xs := by
    rw [← FlatCost.sent len]
    change _ = FlatCost.above ds
    simpa [FlatCost.above,List.map_map,Function.comp_def] using congrArg (fun v => (v.map FlatCost.penalty).sum) e
  rw [exact] at cost
  unfold ds at widthEq cost
  simp only [widthEq] at need
  omega

end RCompress.Brotli.Write.Hole
