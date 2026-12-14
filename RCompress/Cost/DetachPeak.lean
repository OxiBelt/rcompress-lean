import RCompress.Cost.DetachLength

namespace RCompress.Deflate.Detach
open LZ

def ceiling (m : Nat) : List Token :=
  List.replicate m (.copy 32768 258) ++ [.copy 32768 4]

theorem possible (m : Nat) (h : Bytes) (room : 32768 ≤ h.length) :
    ∃ x, Expands limits h (ceiling m) x := by
  have step (n : Nat) (low : 3 ≤ n) (hi : n ≤ 258) :
      Step limits h (.copy 32768 n) (periodic h 32768 n) :=
    ⟨⟨Nat.le_refl _,by omega,low,hi⟩,periodic_length,periodic_spec (by decide) room⟩
  induction m generalizing h with
  | zero => exact ⟨_,piece (step 4 (by decide) (by decide))⟩
  | succ m ih =>
    let p := h++periodic h 32768 258
    have fit : 32768 ≤ p.length := by unfold p;rw [List.length_append];omega
    obtain ⟨y,rest⟩ := ih p fit (fun n lo high =>
      ⟨⟨Nat.le_refl _,by omega,lo,high⟩,periodic_length,periodic_spec (by decide) fit⟩)
    rw [ceiling,List.replicate_succ,List.cons_append]
    exact ⟨_,Expands.cons (step 258 (by decide) (by decide)) rest⟩

theorem tick (m b : Nat) (full : b+m*258 = 32766) :
    meter b (ceiling m) = ⟨258*m+2,258*m+4,257*m+3⟩ := by
  induction m generalizing b with
  | zero =>
    have : b = 32766 := by omega
    subst b;rfl
  | succ m ih =>
    rw [Nat.succ_mul] at full
    have before : b < 32768 := by omega
    have cost : charge b (.copy 32768 258) = ⟨258,258,257⟩ := by
      simp only [charge,borrowed,ite_eq_right (Nat.not_le_of_gt before),
        Nat.min_eq_left (by omega : 258 ≤ 32768-b)]
      rfl
    have eq : ceiling (m+1) = .copy 32768 258 :: ceiling m := by
      rw [ceiling,List.replicate_succ,List.cons_append,ceiling]
    rw [eq,meter,ite_eq_right (Nat.not_le_of_gt before)]
    simp only [cost,Token.size,ih (b+258) (by omega),Charge.mk.injEq];omega

theorem sharp (a : Array UInt8) (room : 32768 ≤ a.size) :
    (detached a (ceiling 127)).length = (ceiling 127).length+32642 ∧
    meter 0 (ceiling 127) = ⟨32768,32770,32642⟩ := by
  obtain ⟨_,valid⟩ := possible 127 a.toList (by simpa)
  have exact : meter 0 (ceiling 127) = ⟨32768,32770,32642⟩ :=
    tick 127 0 (by decide)
  refine ⟨?_,exact⟩
  rw [measured valid,exact]

end RCompress.Deflate.Detach
