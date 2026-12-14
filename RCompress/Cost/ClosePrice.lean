import RCompress.Formats.Deflate.CloseProof

namespace RCompress.Deflate.Allocate
open Collect Splice

def floorPrice (ts : List Ticket) := (ts.map Ticket.short).sum

variable {cap : Nat} {fs : List Entry} {f : Entry}

theorem split (ts : List Ticket) : baseline ts = floorPrice ts + (costs ts).sum := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    simp only [baseline,floorPrice,costs,List.map_cons,List.sum_cons,Ticket.start] at ih ⊢
    omega

theorem upper5 (v : Valid f) (c : 0 < cap) :
    (ticket cap f).short ≤ f.raw.length+5 := by
  let p := Align.endAt 0 f.segments
  have fit : p ≤ 8*f.raw.length := by
    have size := v.located.size;unfold p;omega
  have high := Patch.baseRoom p (EditBudget.base p cap)
  have phase : p+EditBudget.fee p cap ≤ p+42 := by
    rw [← EditBudget.price];exact high
  rw [(measured c v).2.2]
  change (p+EditBudget.fee p cap)/8 ≤ _
  omega

theorem upper11 (v : Valid f) (c : 0 < cap) :
    (ticket cap f).start ≤ f.raw.length+11 := by
  have loc := v.located
  obtain ⟨ps,hit⟩ := EditBudget.options c (Align.endAt 0 f.segments) (Pad.trailing f.raw f.segments) false
  have cost := EditBudget.bytes loc c hit
  obtain ⟨_,gain,price⟩ := measured c v
  simp only [Ticket.start,price,gain,← cost,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  have le := Patch.limit loc hit
  have sz := Patch.appended (ps := ps) loc
  have endAt := (Patch.good (ps := ps) loc).fits
  dsimp only at le sz
  split at le <;> omega

theorem bounds (ok : Inputs fs) (c : 0 < cap) :
    let ts := offers cap fs
    baseline ts ≤ bytes fs+11*fs.length ∧ floorPrice ts ≤ bytes fs+5*fs.length := by
  induction fs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons f fs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    have low := upper5 first c
    have high := upper11 first c
    have tail := ih rest
    simp only [baseline,offers,floorPrice,bytes,List.map_cons,List.sum_cons,
      List.length_cons] at tail ⊢;omega

theorem highBudget {xs : List Nat} (ok : Marginal.Domain xs) {k : Nat}
    (large : Marginal.above 0 xs ≤ k) : Marginal.optimum xs k = xs.sum := by
  have a := Marginal.upperCap ok k
  have b := Marginal.upperCap ok (k+1)
  rw [Nat.min_eq_right large] at a
  rw [Nat.min_eq_right (Nat.le_succ_of_le large),Marginal.saturated ok (k := k+1) (by omega)] at b
  exact a.symm.trans b

theorem lengths {es : List Segment} {limit : Nat} (ok : Inputs fs)
    (hit : plan cap limit fs = some es) :
    let ts := offers cap fs
    (transmit es).length ≤ bytes fs+11*fs.length ∧
    (mandatory ts + Marginal.above 0 (costs ts) ≤ limit →
      (transmit es).length ≤ bytes fs+5*fs.length) := by
  obtain ⟨c,_,_,valid⟩ := selected ok hit
  obtain ⟨a,b⟩ := bounds ok c
  have le := valid.price
  refine ⟨by omega,?_⟩
  intro full
  rw [highBudget (inputPrices ok c) (by omega),split] at le
  omega

end RCompress.Deflate.Allocate
