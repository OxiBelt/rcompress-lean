import RCompress.Algorithms.Periodic
import RCompress.Algorithms.Credit.SpanValid

namespace RCompress.LZ.Credit

/-- Positions count backwards from the end of the initial history.
    Position zero denotes its final byte. -/
def Reads : Token → Nat → Prop
  | .lit _, _ => False
  | .copy d n, j => j < d ∧ d ≤ j+n

def Touches : List Token → Nat → Prop
  | [], _ => False
  | t::ts, j => Reads t j ∨ Touches ts (j+t.size)

def Agree (use : Nat → Prop) (h g : Bytes) :=
  ∀ j, use j → h.reverse[j]? = g.reverse[j]?

variable {p q : Limits} {h g x y : Bytes} {ts : List Token} {t : Token} {j d n : Nat}

theorem below (ok : Touches ts j) : j < (bill ts).seed := by
  induction ts generalizing j with
  | nil => contradiction
  | cons t ts ih =>
    rw [cons,thenDo]
    rcases ok with a|b
    · cases t with
      | lit => contradiction
      | copy d n => exact Nat.lt_of_lt_of_le a.1 (Nat.le_max_left ..)
    · have e := ih b
      simp only [size]
      omega

theorem reads (ok : Copy h d x) (whereAt : Reads (.copy d x.length) j) :
    h.reverse[j]? = x[d-1-j]? := by
  obtain ⟨lo,hi,body⟩ := ok
  change j < d ∧ d ≤ j+x.length at whereAt
  rw [List.getElem?_reverse (by omega),body _ (by omega),
    List.getElem?_append_left (by omega)]
  congr 1;omega

theorem equalCopy (a : Copy h d x) (b : Copy g d y) (len : x.length = y.length) :
    x = y ↔ Agree (Reads (.copy d x.length)) h g := by
  constructor
  · rintro rfl i mem
    rw [reads a mem,reads b mem]
  · intro same
    have hd := a.1
    have ha := a.2.1
    have hb := b.2.1
    have eq : periodic h d x.length = periodic g d x.length := by
      unfold periodic
      apply List.map_congr_left
      intro i mem
      have lt := List.mem_range.mp mem
      have rem := Nat.mod_lt i hd
      have bound := Nat.mod_le i d
      have src := same (d-1-(i%d)) (by unfold Reads;omega)
      rw [List.getElem?_reverse (by omega),List.getElem?_reverse (by omega),
        show h.length-1-(d-1-i%d) = h.length-d+i%d by omega,
        show g.length-1-(d-1-i%d) = g.length-d+i%d by omega] at src
      exact congrArg (fun x : Option UInt8 => x.getD 0) src
    exact a.unique.trans ((periodic_eq_scalar hd ha).symm.trans
      (eq.trans ((periodic_eq_scalar hd hb).trans (by rw [len,← b.unique]))))

end RCompress.LZ.Credit
