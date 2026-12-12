import RCompress.Algorithms.OffsetPrice
import RCompress.Algorithms.IntervalSolver

/-! An additive price for an explicit-offset, raw-literal Zstandard
    path. Numerators are integral. Division and rounding happen only
    when turning a path estimate into a wire bound. -/
namespace RCompress.Zstd.Estimate
open RCompress.Zstd.Seq FSE Wire LZ

def mlMax (s : Nat) := if s = 1 then 4 else if 2 ≤ s ∧ s ≤ 8 then 5 else 6

def extraML (n : Nat) := (Band.selected matchBands n).width
def extraLL (n : Nat) := (Band.selected litBands n).width

def lengthFee (n : Nat) := 99 + 23 * (mlMax (Band.find n matchBands) + extraML n)
def offsetFee (d : Nat) := 23 * firstPrice (d+3)

def price : Token → Nat
  | .lit _ => 200
  | .copy d n => lengthFee n + offsetFee d

def fee (q : Sequence) := 200*q.literals + lengthFee q.length + 23*firstPrice q.offset

def rowBits (q : Sequence) (moves : Nat) := 8*q.literals + (extras q).length + moves

def LL (s w : Nat) : Prop :=
  let band := litBands[s]?.getD default
  4 ≤ w ∧ w ≤ 6 ∧ 23*(w+band.width) ≤ 99+16*band.base

def ML (s w : Nat) := 4 ≤ w ∧ w ≤ mlMax s ∧ mlMax s ≤ w+1

instance (s w : Nat) : Decidable (LL s w) := by unfold LL;dsimp only;infer_instance
instance (s w : Nat) : Decidable (ML s w) := by unfold ML;infer_instance

theorem ll_checked :
    llTable.cells.toList.all (fun c => decide (LL c.symbol c.interval.width)) = true := by
  rw [ll_appendix]
  decide +kernel

theorem ml_checked :
    mlTable.cells.toList.all (fun c => decide (ML c.symbol c.interval.width)) = true := by
  rw [ml_appendix]
  decide +kernel

variable {x y : States} {q : Sequence} {bs : Bits} {n : Nat}

theorem ll_bound {s y i : Nat} (hit : llTable.linear s y = some (i,bs)) : LL s bs.length := by
  obtain ⟨b,cell,_,field⟩ := Table.linear_sound hit
  have mem := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact cell :
    llTable.cells.toList[i]? = some ⟨s,b⟩)
  rw [(prefix_iff.mp field).2,high_length]
  exact of_decide_eq_true (List.all_eq_true.mp ll_checked _ mem)

theorem ml_bound {s y i : Nat} (hit : mlTable.linear s y = some (i,bs)) : ML s bs.length := by
  obtain ⟨b,cell,_,field⟩ := Table.linear_sound hit
  have mem := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact cell :
    mlTable.cells.toList[i]? = some ⟨s,b⟩)
  rw [(prefix_iff.mp field).2,high_length]
  exact of_decide_eq_true (List.all_eq_true.mp ml_checked _ mem)

theorem literal_fee {w : Nat} (fit : n ≤ 131071) (hit : LL (Band.find n litBands) w) :
    4 ≤ w ∧ w ≤ 6 ∧ 23*(w+extraLL n) ≤ 99+16*n := by
  obtain ⟨b,found,lo,_⟩ := Band.locate lit_valid (Nat.zero_le n) (by omega)
  simp only [LL,found,Option.getD_some] at hit
  rw [extraLL,Band.selected_at found]
  omega

theorem residue (fit : n ≤ 131071) : 23*extraLL n ≤ 16*n := by
  have all : litBands.all (fun b => decide (23*b.width ≤ 16*b.base)) = true := by decide +kernel
  obtain ⟨b,found,lo,_⟩ := Band.locate lit_valid (Nat.zero_le n) (by omega)
  have ok : 23*b.width ≤ 16*b.base :=
    of_decide_eq_true (List.all_eq_true.mp all b (List.mem_of_getElem? found))
  rw [extraLL,Band.selected_at found]
  omega

theorem extra_bits (q : Sequence) :
    (extras q).length = q.offset.log2 + extraML q.length + extraLL q.literals := by
  simp [extras,extraML,extraLL,Band.tailBits,Wire.high_length,Wire.low_length,Nat.add_assoc]

theorem ml_range (s : Nat) : 4 ≤ mlMax s ∧ mlMax s ≤ 6 := by
  unfold mlMax
  split
  · omega
  · split <;> omega

theorem offset_range {v : Nat} (direct : 4 ≤ v) :
    7 ≤ firstPrice v ∧ 4 ≤ updateBits v.log2 ∧ updateBits v.log2 ≤ 5 := by
  have hi : 2 ≤ v.log2 := (Nat.le_log2 (by omega)).mpr direct
  unfold firstPrice updateBits
  split <;> omega

theorem local_bound (fit : q.literals ≤ 131071) (direct : 4 ≤ q.offset)
    (hit : previous defaults (codes q) y = some (x,bs)) :
    23*rowBits q bs.length ≤ fee q ∧ fee q ≤ 25*rowBits q bs.length ∧ bs.length ≤ 17 := by
  simp only [previous,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨l,bl,left,o,bo,off,m,bm,matchCode,rfl,rfl⟩ := hit
  have hl := literal_fee fit (ll_bound left)
  have hm := ml_bound matchCode
  have ho := of_length off
  have cap := ml_range (Band.find q.length matchBands)
  have minOf := offset_range direct
  simp only [ML,codes,fee,rowBits,lengthFee,firstPrice,extra_bits,List.length_append]
    at hm ho minOf ⊢
  omega

theorem last_bound (fit : q.literals ≤ 131071) (direct : 4 ≤ q.offset)
    (hit : previous defaults (codes q) zero = some (x,bs)) :
    23*rowBits q 17 ≤ fee q+108 ∧ fee q ≤ 25*rowBits q 17 := by
  obtain ⟨_,lo,cap⟩ := local_bound fit direct hit
  have := residue fit
  have := (ml_range (Band.find q.length matchBands)).1
  have := (offset_range direct).2.1
  simp only [fee,lengthFee,firstPrice,rowBits,extra_bits] at lo ⊢
  omega

end RCompress.Zstd.Estimate
