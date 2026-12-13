import RCompress.Algorithms.ZstdTable

/-! Factor each match quote before assigning a literal-length code.
    The two groups must be kept separate because only a nonfinal
    sequence updates the literal-length state. -/
namespace RCompress.Zstd.BitPath.Stage
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq Wire

structure Pending where
  label : Label
  head : List Token
  stop : Nat
  deriving Repr, Inhabited

def last (g : Graph) (i d n : Nat) : Pending :=
  let mlStep := atCell ml 0 (Band.find n matchBands)
  let fee := 17 + 8*(g.input.size-(i+n)) + Estimate.extraML n + (d+3).log2
  ⟨⟨⟨0,mlStep.1⟩,fee⟩,[.copy d n],i+n⟩

def previous (d n : Nat) (x : Entry) : Pending :=
  let mlStep := atCell ml x.label.state.ml (Band.find n matchBands)
  let fee := x.label.bits + Estimate.extraML n + mlStep.2 + firstPrice (d+3)
  ⟨⟨⟨x.label.state.ll,mlStep.1⟩,fee⟩,.copy d n :: x.head,x.stop⟩

def assign (final : Bool) (p : Nat) (x : Pending) : Entry :=
  let llStep := atCell ll x.label.state.ll (Band.find p litBands)
  let fee := 8*p + Estimate.extraLL p + if final then 0 else llStep.2
  ⟨⟨⟨llStep.1,x.label.state.ml⟩,x.label.bits+fee⟩,x.head,x.stop⟩

theorem assign_last (g : Graph) (i p d n : Nat) :
    assign true p (last g i d n) = launch g i p d n := by
  simp [assign,last,launch,finalFee,applySymbols,project,zero,lit,mat,codes,
    extra,Estimate.extraLL,Estimate.extraML]
  omega

theorem assign_prev (x : Entry) (p d n : Nat) :
    assign false p (previous d n x) = join p d n x := by
  simp [assign,previous,join,Label.push,applySymbols,codes,extra,Estimate.extraLL,
    Estimate.extraML,firstPrice]
  omega

def Well (final : Bool) (x : Pending) :=
  x.label.state.Valid ∧ (final = true → x.label.state.ll = 0)

variable {u v : Pending} {p : Nat} {final : Bool}

theorem ll_gap (a b : Nat) (left : a < 4) (right : b < 4) (fit : p ≤ 131071) :
    let l := atCell ll a (Band.find p litBands)
    let r := atCell ll b (Band.find p litBands)
    l.2 + FSE.penalty l.1 r.1 ≤ r.2 + FSE.penalty a b := by
  have active : Defaultable ⟨p,4,3⟩ := by simp [Defaultable,sized,fit]
  have le := (step_bound (a := ⟨a,0⟩) (b := ⟨b,0⟩)
    ⟨left,by exact Nat.zero_lt_succ _⟩ ⟨right,by exact Nat.zero_lt_succ _⟩ active).2.2
  simp only [applySymbols,codes,gap] at le ⊢
  have z : FSE.penalty 0 0 = 0 := rfl
  omega

theorem monotone (a : Well final u) (b : Well final v) (fit : p ≤ 131071)
    (le : u.label.le v.label) :
    (assign final p u).label.le (assign final p v).label := by
  have bound := ll_gap _ _ a.1.1 b.1.1 fit
  cases final with
  | false =>
    simp only [assign,Label.le,gap,Bool.false_eq_true,↓reduceIte] at le ⊢
    omega
  | true =>
    simp only [assign,Label.le,gap,a.2 rfl,b.2 rfl,↓reduceIte,FSE.penalty,Nat.lt_irrefl] at le ⊢
    omega

end RCompress.Zstd.BitPath.Stage
