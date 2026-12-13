import RCompress.Cost.GapThreshold
import RCompress.Algorithms.DepthBank

namespace RCompress.PrefixCode.PM.Gaps

variable {hist maskA maskB : Prices} {i : Nat}

theorem zero (hist : Prices) (i : Nat) :
    0 < width (mask 0 hist) i ↔ 0 < width hist i := by
  refine ⟨?_,covers 0 hist i⟩
  intro live
  apply (origin hist i).mp
  by_cases small : i < (render 0 (gaps hist)).length
  · simpa only [mask,width,List.getElem?_append_left small] using live
  simp only [mask,width,List.getElem?_append_right (Nat.le_of_not_gt small)] at live
  rw [List.getElem?_replicate] at live
  split at live <;> contradiction

theorem activeCount (covers : Covers hist maskA) :
    (active hist).length ≤ (active maskA).length := by
  induction hist generalizing maskA with
  | nil => exact Nat.zero_le _
  | cons h hs ih =>
    have later := ih covers.later
    cases h with
    | zero =>
      rw [active_zero]
      cases maskA with
      | nil => exact later
      | cons m ms =>
        rw [List.tail_cons] at later
        cases m with
        | zero => rwa [active_zero]
        | succ m => rw [active_cons,List.length_cons];omega
    | succ h =>
      have pos : 0 < width maskA 0 := covers _ (show 0 < width ((h+1)::hs) 0 from Nat.zero_lt_succ _)
      cases maskA with
      | nil => contradiction
      | cons m ms =>
        cases m with
        | zero => contradiction
        | succ m =>
          rw [active_cons,active_cons,List.length_cons,List.length_cons]
          exact Nat.succ_le_succ later

theorem sameSupport (len : maskA.length = hist.length)
    (same : ∀ i, 0 < width maskA i ↔ 0 < width hist i) (ws : Prices) :
    compress maskA hist = active hist ∧ insertZeros maskA ws = insertZeros hist ws := by
  induction hist generalizing maskA ws with
  | nil =>
    have eq := List.length_eq_zero_iff.mp len
    subst maskA;exact ⟨rfl,rfl⟩
  | cons w hist ih =>
    cases maskA with
    | nil => contradiction
    | cons m ms =>
      have tail := ih (maskA := ms) (Nat.succ.inj len) (fun i => same (i+1))
      have matchHead : 0 < m ↔ 0 < w := same 0
      cases m <;> cases w
      · simpa only [compress,insertZeros,active_zero,List.tail_cons,List.cons.injEq,true_and] using tail ws
      · omega
      · omega
      · simpa only [compress,insertZeros,List.headD_cons,List.tail_cons,active_cons,
          List.cons.injEq,true_and] using tail ws.tail

theorem unchanged (hist : Prices) (d : Nat) : forced (mask 0 hist) hist d = sparse hist d := by
  have eq := sameSupport (length 0 hist) (zero hist)
  rw [forced,(eq []).1,(eq _).2,sparse]

theorem count_zero (hist : Prices) : (active (mask 0 hist)).length = (active hist).length :=
  Nat.le_antisymm (activeCount (fun i => (zero hist i).mp)) (activeCount (covers _ _))

end RCompress.PrefixCode.PM.Gaps
