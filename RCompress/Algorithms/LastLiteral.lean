import RCompress.Checksum.PrefixLaw
import RCompress.Formats.Deflate.WirePath

namespace RCompress.Deflate.Last
open LZ

def ending (xs : Bytes) := xs[257]?.getD 0

def patch (ts : List Token) (out : Bytes) : List Token :=
  match ts with
  | [] => []
  | .lit c::us => .lit c :: patch us (out.drop 1)
  | .copy d n::us =>
    let next := patch us (out.drop n)
    if n = 258 then .copy d 257 :: .lit (ending out) :: next else .copy d n :: next

def added : List Token → Bytes → Bytes
  | [],_ => []
  | .lit _::ts,out => added ts (out.drop 1)
  | .copy _ n::ts,out =>
    let next := added ts (out.drop n)
    if n = 258 then ending out :: next else next

variable {ts : List Token} {d : Nat} {h a y out : Bytes}

theorem last_byte (step : Step limits h (.copy d 258) a) (y : Bytes) :
    ending (a++y) = lane h d 257 := by
  have len := step.2.1
  have eq := step.2.2.unique.trans (periodic_eq_scalar (n := a.length) step.2.2.1 step.2.2.2.1).symm
  rw [ending,List.getElem?_append_left (by omega),eq,periodic_read (by omega : 257 < a.length)]
  rfl

theorem replace (step : Step limits h (.copy d 258) a) (later : Expands limits (h++a) ts y) :
    Expands limits h (.copy d 257 :: .lit (ending (a++y)) :: ts) (a++y) := by
  have len := step.2.1
  have first : Step limits h (.copy d 257) (a.take 257) := by
    refine ⟨⟨step.1.1,by decide,by decide,by decide⟩,by rw [List.length_take,len];rfl,?_⟩
    rw [step.2.2.first (show 257 ≤ a.length by omega)]
    exact periodic_spec step.2.2.1 step.2.2.2.1
  have endEq : a.take 257 ++ [ending (a++y)] = a := by
    have valid : 257 < a.length := by omega
    rw [ending,List.getElem?_append_left valid,List.getElem?_eq_getElem valid,
      Option.getD_some,← List.take_succ_eq_append_getElem valid]
    exact List.take_of_length_le (by omega)
  have rest : Expands limits (h++a.take 257++[ending (a++y)]) ts y := by
    rw [List.append_assoc,endEq];exact later
  have path := Expands.cons first (Expands.cons (t := .lit (ending (a++y))) rfl rest)
  rw [← List.append_assoc,endEq] at path
  exact path

theorem same (path : Expands limits h ts out) : Expands limits h (patch ts out) out := by
  induction path with
  | nil => exact .nil _
  | @cons h t ts a y step rest ih =>
    have drop : (a++y).drop t.size = y := by rw [← step.size,List.drop_left]
    cases t with
    | lit c =>
      rw [Token.size] at drop
      rw [patch,drop]
      exact .cons step ih
    | copy d n =>
      rw [Token.size] at drop
      rw [patch,drop]
      by_cases last : n = 258
      · subst n;exact replace step ih
      · simp only [ite_eq_right last];exact .cons step ih

end RCompress.Deflate.Last
