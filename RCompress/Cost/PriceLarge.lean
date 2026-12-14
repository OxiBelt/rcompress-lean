import RCompress.Cost.PriceMinimum

namespace RCompress.Brotli.Bridge.Spectrum
open Wire PhaseMap

def extendedPrice (rows : List Row) := octets (14+suffixPrice true rows)

theorem large_price (w : Window) (flag : w.large = true) (rows : List Row) :
    (serialize w rows).length = extendedPrice rows := by
  rw [← exact_quote,quoteBytes,large_width flag,flag,extendedPrice]

theorem two (rows : List Row) : 2 ≤ extendedPrice rows := by
  unfold extendedPrice octets;omega

def delayed : Nat → List Row
  | 0 => [ending]
  | n+1 => skip false :: delayed n

theorem inserted (n : Nat) : Universal (delayed n) := by
  induction n with
  | zero => exact endRow (fun _ h => ⟨h,.part stop_ok .empty⟩)
  | succ n ih => exact prepend (blank false) ih

theorem suffix_delay (n : Nat) :
    suffixPrice true (delayed (n+1)) = 14+8*n := by
  induction n with
  | zero =>
    have start : suffixPrice true [ending] = 2 := by
      simp only [suffixPrice,ending,Row.effect,before_linear];rfl
    rw [delayed,suffixPrice,delayed,start]
    rfl
  | succ n ih =>
    have price (k : Nat) : ((skip false).effect true).prepend k = 6+up k :=
      skip_price k false
    rw [delayed,suffixPrice,price,ih]
    unfold up
    omega

def exampleFor : Nat → List Row
  | 0 => [ending]
  | 1 => [skip true]
  | n+2 => delayed (n+1)

theorem all_sizes (j : Nat) :
    Universal (exampleFor j) ∧ extendedPrice (exampleFor j) = 2+j := by
  rcases j with _|(_|n)
  · refine ⟨inserted 0,?_⟩
    decide +kernel
  · refine ⟨endRow (blank true),?_⟩
    decide +kernel
  · refine ⟨inserted _,?_⟩
    rw [extendedPrice,exampleFor,suffix_delay]
    unfold octets;omega

theorem large_minimum {m b : Nat} (pos : 2 ≤ b) (store : List Row → Fin m)
    (retain : ∀ x y, Universal x → Universal y → extendedPrice x ≤ b →
      extendedPrice y ≤ b → store x = store y → extendedPrice x = extendedPrice y) :
    b-1 ≤ m := by
  apply (Numbering.numbers (b-1) (by omega)).minimum
    (fun i => (store (exampleFor i.val)).val) _ m
  · exact fun i => (store _).isLt
  · intro i j eq
    obtain ⟨x,s⟩ := all_sizes i.val
    obtain ⟨y,t⟩ := all_sizes j.val
    have same := retain _ _ x y (by omega) (by omega) (Fin.ext eq)
    exact Fin.ext (by omega)

end RCompress.Brotli.Bridge.Spectrum
