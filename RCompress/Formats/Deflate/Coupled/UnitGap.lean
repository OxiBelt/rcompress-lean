import RCompress.Formats.Deflate.Coupled.WidthFloor

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic RCompress.Deflate.Learned Wire PrefixCode

def pairVector (i n : Nat) :=
  List.replicate i 0 ++ [1] ++ List.replicate (255-i) 0 ++ [1] ++
    List.replicate (n-257) 0

theorem vector_size {i n : Nat} (small : i < 256) (len : 257 ≤ n) :
    (pairVector i n).length = n := by
  simp only [pairVector,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem vector_at {i n k : Nat} (small : i < 256) (len : 257 ≤ n) (bound : k < n) :
    (pairVector i n)[k]? = some (if k = i ∨ k = 256 then 1 else 0) := by
  simp only [pairVector,List.getElem?_append,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil,List.getElem?_replicate,List.getElem?_singleton]
  repeat' first | omega | split | rfl

theorem pair_form {b : Model} {x : UInt8} (live : Carries b x) (ok : usedBits b x = 2) :
    b.books.literals = pairVector x.toNat b.books.literals.length := by
  obtain ⟨one,two⟩ := (pair live).2.mp ok
  have lt := x.toNat_lt
  have cap : 256 < b.books.literals.length := width_pos (by rw [two];decide)
  apply List.ext_getElem
  · exact (vector_size lt cap).symm
  intro i left right
  have eq := vector_at lt cap left
  rw [List.getElem?_eq_getElem right] at eq
  have amount : b.books.literals[i] = PrefixCode.width b.books.literals i := by
    rw [PrefixCode.width,List.getElem?_eq_getElem left,Option.getD_some]
  rw [Option.some.inj eq,amount]
  split
  next yes => rcases yes with rfl|rfl <;> assumption
  next no =>
    exact exhaust b.books.left (by decide) one two (by omega) (by omega) (by omega)

end RCompress.Deflate.Coupled
