import RCompress.Formats.Zstd.Reverse.DeferredEntry

namespace RCompress.Zstd.Backward.Deferred.Reduce
open Anchor RCompress.Zstd.Seq

def regular (d : Nat) := decide (updateBits (d+3).log2 = 5)

def defer (d : Nat) (last : Bool) := last || regular d

def collectFive (d : Nat) (last : Bool) := if !last && regular d then 5 else 0

theorem repeat_rate {v : Nat} (small : v ≤ 3) : updateBits v.log2 = 5 := by
  have h := Nat.log2_le_self v
  unfold updateBits;split <;> omega

theorem correction (p : Prior) (a : Nat) (x t : Bool) (r : Repeats) (l : Nat) :
    collectFive a t + (Entry.mk p a x (defer a t)).pay r l =
      (Entry.mk p a x t).pay r l := by
  let v := (Entry.mk p a x t).value r l
  have prices : v ≤ 3 ∨ v = a+3 := Anchor.alphabet ..
  change collectFive a t + charge (defer a t) v = charge t v
  cases t with
  | true => simp [collectFive,defer]
  | false =>
    by_cases yes : regular a
    · have rate : updateBits v.log2 = 5 := by
        rcases prices with low|large
        · exact repeat_rate low
        · rw [large];exact of_decide_eq_true yes
      simp [collectFive,defer,yes,charge,firstPrice,rate,Nat.add_comm]
    · simp [collectFive,defer,yes]

theorem critical (d : Nat) : regular d = false ↔ 61 ≤ d ∧ d ≤ 508 := by
  have h := Nat.log2_lt (k := 6) (show d+3 ≠ 0 by omega)
  have j := Nat.log2_lt (k := 9) (show d+3 ≠ 0 by omega)
  unfold regular updateBits
  split <;> simp <;> omega

def price (last : Bool) (r : Repeats) := (Entry.start 61 last).pay r 1

theorem necessary_flag :
    ¬∃ n, ∀ r, price false r = n + price true r := by
  rintro ⟨n,h⟩
  have one := h ⟨61,1,4⟩
  have two := h Zstd.initial
  change 5 = n+0 at one
  change 10 = n+6 at two
  omega

end RCompress.Zstd.Backward.Deferred.Reduce
