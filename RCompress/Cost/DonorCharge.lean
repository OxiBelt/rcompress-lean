import RCompress.Formats.Deflate.DonorUse

namespace RCompress.Deflate.Variant.Donor
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

def histogram (ts : List Token) (s : Nat) := (Training.left ts).count s

def baseline (b : Books) (ts : List Token) :=
  PrefixCode.bill b.literals (Training.left ts) + PrefixCode.bill b.distances (Training.right ts) + Training.extras ts

def price (b : Books) (ts : List Token) (x : Choice) :=
  histogram ts x.symbol + histogram ts 285 * allotted b x

variable {b : Books} {x : Choice} {s : Nat} {ts : List Token} {u : List Nat} {bs : Bits}

theorem diff (base : Base b) (ok : Can b x) (le : s ≤ 285)
    (keep : x.split = true ∨ s ≠ x.symbol) :
    width (revise base ok).literals s = width b.literals s +
      (if s = x.symbol then 1 else 0) + (if s = 285 then allotted b x else 0) := by
  have := ok.1
  by_cases eq : s = 285
  · subst s
    have miss : width b.literals 285 = 0 := base.2.2.1
    rw [miss,ite_eq_right (by omega : ¬285 = x.symbol),ite_eq_left rfl,Nat.zero_add]
    exact target base ok
  · rw [widths base ok (by omega),ite_eq_right eq,Nat.add_zero]
    split
    next h =>
      rw [remaining,ite_eq_left (keep.resolve_right (fun no => no h)),allotted,
        keep.resolve_right (fun no => no h),h]
      rfl
    next => simp

theorem change_bill (base : Base b) (ok : Can b x) (range : ∀ j ∈ u, j ≤ 285)
    (keep : x.split = true ∨ x.symbol ∉ u) :
    PrefixCode.bill (revise base ok).literals u = PrefixCode.bill b.literals u +
      u.count x.symbol + u.count 285 * allotted b x := by
  induction u with
  | nil => simp [PrefixCode.bill]
  | cons i is ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp range
    rw [List.mem_cons] at keep
    have result := ih tail (by grind)
    have first := diff base ok one (by grind)
    simp only [PrefixCode.bill,List.map_cons,List.sum_cons,List.count_cons,beq_iff_eq,
      Nat.add_mul,first] at *
    split <;> split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem range (base : Base b) (ok : Can b x) (ready : Ready (revise base ok).ll
    (revise base ok).dd ts) : ∀ i ∈ Training.left ts, i ≤ 285 := by
  intro i mem
  have bound := width_pos ((Training.active _ ready).1 _ mem)
  have cap := (valid base ok).1.2.1
  omega

theorem predicted (base : Base b) (ok : Can b x) (input : Events b.ll b.dd ts bs)
    (accept : permits ts x) :
    (body (revise base ok).ll (revise base ok).dd ts).length =
      baseline b ts + price b ts x := by
  rw [Training.body_price,change_bill base ok (range base ok ((available base ok input).mpr accept))
    accept]
  unfold baseline price histogram
  change _ + PrefixCode.bill b.distances _ + _ = _
  omega

end RCompress.Deflate.Variant.Donor
