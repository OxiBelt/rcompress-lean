import RCompress.Formats.Brotli.AuxWriter
import RCompress.Spec.WidthStop

namespace RCompress.Brotli.Run.Aux
open Wire PrefixCode

/-- Equivalence measured by the set of symbols and the length of
    each active codeword. The competing spelling need not give us a
    witness about the main or auxiliary arrays it used. -/
def Has (c : Code) (ws : List Nat) :=
  ∀ i, (c.Active i ↔ 0 < width ws i) ∧ (c.Active i → (c.word i).length = width ws i)

variable {ws ys : List Nat} {c : Code} {limit n : Nat}

theorem book_has (ok : Input limit ws) : Has (book ok) ws :=
  fun _ => ⟨Iff.rfl,fun _ => book_size ..⟩

theorem widths_eq (same : Has c ws) (made : complete n ys = some c) :
    ∀ i, width ys i = width ws i := by
  obtain ⟨fit,_,rfl⟩ := complete_inv made
  intro i
  obtain ⟨active,len⟩ := same i
  change 0 < width ys i ↔ 0 < width ws i at active
  change 0 < width ys i → (word .shorterFirst ys i).length = width ws i at len
  rw [book_size] at len
  by_cases pos : 0 < width ys i
  · exact len pos
  · omega

theorem last_bound (closed : Closed ys) (same : ∀ i, width ys i = width ws i) :
    ys.length ≤ ws.length := by
  by_cases enough : ys.length ≤ ws.length
  · exact enough
  have low : ys.length - 1 < ys.length := by omega
  have hi : ws.length ≤ ys.length - 1 := by omega
  have zero := same (ys.length-1)
  rw [width,width,List.getElem?_eq_getElem low,List.getElem?_eq_none hi] at zero
  rw [Closed,List.getLast?_eq_getElem?,List.getElem?_eq_getElem low] at closed
  exact False.elim (closed (congrArg some zero))

theorem unique (a : Closed ws) (b : Closed ys) (same : ∀ i, width ys i = width ws i) :
    ys = ws := by
  have eq := Nat.le_antisymm (last_bound b same) (last_bound a (fun i => (same i).symm))
  apply List.ext_getElem eq
  intro i left right
  simpa [width,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] using same i

end RCompress.Brotli.Run.Aux
