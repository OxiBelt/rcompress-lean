import RCompress.Formats.Zstd.Templates.StreamDecode

namespace RCompress.Zstd.Templates
open Wire Huffman

def rawFee (n : Nat) := if n < 32 then 1 else if n < 4096 then 2 else 3

theorem raw_cost (n : Nat) : (Literals.rawHeader 0 n).length = rawFee n := by
  unfold Literals.rawHeader rawFee
  split
  · simp [pack_length]
  split <;> simp [pack_length]

theorem cost_limit (p : Plan) (n : Nat) :
    p.bill n = Literals.fee n +
      ((if p.fresh then Reduction.bound p.origin else 0)+size n) := by
  exact (p.precise n).symm.trans (p.same n).symm

theorem base (n : Nat) :
    (n < 1024 → size n = n/2+1 ∧ Literals.fee n = 3) ∧
    (1024 ≤ n → size n ≤ n/2+10 ∧ Literals.fee n ≤ 5) := by
  constructor
  · intro h
    simp [size,Literals.layout,Literals.fee,h,Nat.not_le_of_lt h,Pairs.size]
  · intro h
    have top := (Pairs.span (n := n) (by omega)).2
    unfold Pairs.size at top
    simp only [size,Literals.layout,decide_eq_true_eq,ite_eq_left h,Literals.fee]
    repeat' first | omega | split

theorem breaks (a : Pairs.Origin) (n : Nat) :
    let fresh := (Plan.mk a true).bill n
    let reuse := (Plan.mk a false).bill n
    (n ≤ 16 → n+rawFee n ≤ fresh) ∧
    (33 ≤ n → fresh < n+rawFee n) ∧
    (7 ≤ n → reuse < n+rawFee n) ∧
    (39 ≤ n → fresh+1 < n) ∧
    (11 ≤ n → reuse+1 < n) := by
  have both := base n
  have range : 5 ≤ Reduction.bound a ∧ Reduction.bound a ≤ 14 :=
    ⟨(Reduction.runs (Reduction.group a)).2.1,(Reduction.runs (Reduction.group a)).2.2.1⟩
  simp only [cost_limit,↓reduceIte,Bool.false_eq_true,Nat.zero_add,rawFee]
  split <;> first | omega | (split <;> omega)

theorem boundaries :
    (Plan.mk 0 true).cost 16 = 17 ∧
    (Plan.mk 240 true).cost 32 = 34 ∧
    (Plan.mk 240 true).cost 38+1 = 38 ∧
    (Plan.mk 0 false).cost 6 = 7 ∧
    (Plan.mk 0 false).cost 10+1 = 10 := by decide +kernel

end RCompress.Zstd.Templates
