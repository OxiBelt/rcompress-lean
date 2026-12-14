import RCompress.Formats.Deflate.Dynamic

namespace RCompress.Deflate.Screen
open Wire LZ PrefixCode RCompress.Deflate.Dynamic

/-- Largest saving over a fixed token. Count eleven only when
    a high length symbol may take a one-bit code. -/
def fee (wide : Bool) : Token → Nat
  | .lit x => symbolWidth x.toNat - 1
  | .copy _ n => if wide ∧ 280 ≤ lengthSymbol n then 11 else 10

def total (wide : Bool) (ts : List Token) := (ts.map (fee wide)).sum

def credit (ts : List Token) := max (total false ts) (total true ts-8)

def Profile (b : Books) (wide : Bool) :=
  ∀ i, 280 ≤ i → width b.literals i = 1 → wide = true

variable {b : Books} {ts : List Token} {t : Token} {wide : Bool}

theorem item (qualify : Profile b wide) (ok : permitted b.ll b.dd (some t)) :
    (emit fixedLL fixedD (some t)).length ≤ (emit b.ll b.dd (some t)).length + fee wide t := by
  cases t with
  | lit x =>
    have nz := b.ll.progress ok
    change (fixedWord x.toNat).length ≤ (b.ll.word x.toNat).length + (symbolWidth x.toNat-1)
    rw [fixedWord,high_length];omega
  | copy d n =>
    obtain ⟨_,_,_,_,a,c⟩ := ok
    have used := b.ll.progress a
    have dist := b.dd.progress c
    have pos : 257 ≤ lengthSymbol n := Nat.le_add_right ..
    have cost : (b.ll.word (lengthSymbol n)).length = width b.literals (lengthSymbol n) :=
      book_size ..
    have bound := qualify (lengthSymbol n)
    simp only [emit,List.length_append,fixedLL,fixedD,uniform,fixedWord,high_length,fee]
    by_cases large : 280 ≤ lengthSymbol n
    · have eight : symbolWidth (lengthSymbol n) = 8 := by
        unfold symbolWidth;repeat' first | omega | split
      rw [eight]
      split
      next => omega
      next no =>
        have ne : width b.literals (lengthSymbol n) ≠ 1 := fun eq => no ⟨bound large eq,large⟩
        omega
    · have seven : symbolWidth (lengthSymbol n) = 7 := by
        unfold symbolWidth;repeat' first | omega | split
      rw [seven];split <;> omega

theorem tokens (q : Profile b wide) (ready : Ready b.ll b.dd ts) :
    (body fixedLL fixedD ts).length + (b.ll.word 256).length ≤
      (body b.ll b.dd ts).length + 7 + total wide ts := by
  induction ts with
  | nil =>
    have endCode : (fixedLL.word 256).length = 7 := by decide +kernel
    simp only [body,emit,endCode,total,List.map_nil,List.sum_nil];omega
  | cons t ts ih =>
    obtain ⟨one,rest⟩ := ready_cons.mp ready
    have first := item q one
    have next := ih rest
    simp only [body,List.length_append,total,List.map_cons,List.sum_cons] at next ⊢;omega

theorem sizes (ts : List Token) : total false ts ≤ 10*ts.length ∧ total true ts ≤ 11*ts.length := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
    have localFee : fee false t ≤ 10 ∧ fee true t ≤ 11 := by
      cases t <;> simp only [fee,symbolWidth,Bool.false_eq_true,false_and,↓reduceIte] <;> repeat' first | omega | split
    omega

theorem short (size : ts.length ≤ 8) : credit ts ≤ 80 := by
  have := sizes ts;unfold credit;omega

theorem literals (xs : Bytes) :
    credit (xs.map Token.lit) ≤ 8*xs.length := by
  have le (wide : Bool) : total wide (xs.map Token.lit) ≤ 8*xs.length := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,fee,symbolWidth] at *
      repeat' first | omega | split
  have := le true
  have := le false
  unfold credit;omega

end RCompress.Deflate.Screen
