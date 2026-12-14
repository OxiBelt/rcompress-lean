import RCompress.Formats.Deflate.DonorBest

namespace RCompress.Deflate.Variant.Donor
open LZ Wire RCompress.Deflate.Dynamic

theorem passes (ts : List Token) : (Training.left ts).length = ts.length+1 := by
  simp [Training.left]

theorem count (b : Books) : (listed b).length ≤ 569 := by
  have many : pairs.length = 570 := by decide +kernel
  have miss : (⟨256,false⟩ : Choice) ∈ pairs := by
    exact List.mem_flatMap.mpr ⟨256,List.mem_range.mpr (by decide),List.mem_cons_self⟩
  have lt : (pairs.filter (fun x => decide (Can b x))).length ≠ pairs.length := by
    intro eq
    have can : Can b ⟨256,false⟩ :=
      of_decide_eq_true ((List.length_filter_eq_length_iff.mp eq) _ miss)
    have bad := can.2.2.2 rfl
    exact Bool.false_ne_true bad
  have le := List.length_filter_le (fun x => decide (Can b x)) pairs
  rw [listed,List.length_attachWith]
  omega

theorem bound {b : Books} (base : Base b) (ts : List Token) (tax : Allowed b → Nat) :
    1 ≤ (rows (tally ts) tax).length ∧ (rows (tally ts) tax).length ≤ 569 := by
  refine ⟨List.length_pos_iff.mpr (sortable base ts tax),?_⟩
  simp only [rows,candidates,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (count b)

/-- The extra block bits from selecting on payload alone never exceed the header difference. -/
theorem payload_regret {b : Books} (base : Base b) {ts : List Token} {bs : Bits}
    (input : Events b.ll b.dd ts bs) (coder : Describe.Coder) (pos : Nat) :
    let first := leanest base ts
    let last := winner base ts coder
    let one := piece base first.property ts (coder.encode (revise base first.property))
    one.span pos + fee base coder last ≤
      (result base ts coder).span pos + fee base coder first := by
  have keep : permits ts (winner base ts coder).val := (selected base ts (fee base coder)).1
  have cheaper := (leanest_best base input (winner base ts coder).property keep).2
  simp only [piece,result,Splice.Piece.span,List.length_append,fee]
  omega

end RCompress.Deflate.Variant.Donor
