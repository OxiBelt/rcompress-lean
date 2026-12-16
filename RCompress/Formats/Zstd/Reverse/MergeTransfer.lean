import RCompress.Formats.Zstd.Sizing
import RCompress.Formats.Zstd.Reverse.MergeLiteral
import RCompress.Formats.Zstd.Reverse.MergeMatch

namespace RCompress.Zstd.Backward.Fuse
open RCompress.Zstd.Quotient RCompress.Zstd.Seq FSE RCompress.Wire

def advance (s : Class) (q : Sequence) := (applySymbols (codes q) s).1

def pay (s : Class) (last : Bool) (q : Sequence) :=
  extra q + if last then 0 else (applySymbols (codes q) s).2

def net (s : Class) (last : Bool) (l v x y : Nat) : Nat :=
  let a := advance s ⟨0,1,y⟩
  let b := advance a ⟨l,v,x⟩
  let c := advance s ⟨l,v,x+y⟩
  (pay a false ⟨l,v,x⟩ + pay s last ⟨0,1,y⟩) -
    (pay s last ⟨l,v,x+y⟩ + gap c b)

theorem transfer {s : Class} (valid : s.Valid) {last : Bool} (terminal : last → s.ll = 0)
    {l x y : Nat} (lit : l ≤ 131071) (a : 3 ≤ x) (b : 3 ≤ y) (fit : x+y ≤ 131074) (v : Nat) :
    let first := Sequence.mk l v x
    let second := Sequence.mk 0 1 y
    let joined := Sequence.mk l v (x+y)
    let right := advance s second
    pay s last joined + gap (advance s joined) (advance right first) + 9 ≤
      pay right false first + pay s last second := by
  have ll := literal valid.1 terminal lit
  have ml := mergeLength valid.2 last a b fit
  have low : 4 ≤ updateBits v.log2 := by unfold updateBits;split <;> decide
  have free : (Band.selected litBands 0).width = 0 := by decide +kernel
  cases last <;>
    simp only [advance,pay,applySymbols,codes,extra,gap,Saves,width,
      show (1 : Nat).log2 = 0 by decide,show updateBits 0 = 5 by decide,free,
      Bool.false_eq_true,ite_true,ite_false] at ll ml ⊢ <;>
    omega

theorem net_low {s : Class} (valid : s.Valid) {last : Bool} (terminal : last → s.ll = 0)
    {l x y : Nat} (lit : l ≤ 131071) (a : 3 ≤ x) (b : 3 ≤ y) (fit : x+y ≤ 131074) (v : Nat) :
    9 ≤ net s last l v x y := by
  have le := transfer valid terminal lit a b fit v
  unfold net
  dsimp only at le ⊢
  omega

theorem tight :
    net ⟨0,0⟩ true 0 64 34 33 = 9 ∧ net ⟨1,0⟩ false 1 1 34 33 = 9 := by
  decide +kernel

end RCompress.Zstd.Backward.Fuse
