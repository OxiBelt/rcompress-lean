import RCompress.Prefix.GrowBand

namespace RCompress.PrefixCode.Threshold.Slice

/-- Fill completed stages back to front. The final two stages are
    available arithmetically before writing a single cell. -/
def direct (B w : Nat) : Nat → Table w
  | 0 => Array.replicate 8 #[]
  | n+1 =>
    let j := 7-n
    let t := direct B w n
    t.setIfInBounds j (growLine B w j (lookup t B) (ceiling j-1))

theorem level_count (B w n : Nat) : (direct B w n).size = 8 := by
  induction n with
  | zero => simp [direct]
  | succ n ih => simp [direct,ih]

variable {B w start n : Nat}

def Built (B start : Nat) (t : Table w) :=
  ∀ j, start ≤ j → j < 8 → t[j]? = some (makeRow (Cache.build 10) B w j)

theorem later {t : Table w} (cap : Covers B w) (done : Built B start t) :
    Later B start (lookup t B) := by
  intro j b x lo hi ready
  rw [← lookup_eq cap hi ready]
  by_cases early : j < 8
  · simp only [lookup,done j lo early,make,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_range early,Option.map_some]
  · have eq : j = 8 ∨ j = 9 := by omega
    rcases eq with rfl | rfl <;> simp [lookup]

theorem built (cap : Covers B w) (le : n ≤ 8) : Built B (8-n) (direct B w n) := by
  induction n with
  | zero => intro j lo hi; omega
  | succ n ih =>
    have done := ih (by omega)
    have spec := later cap done
    rw [show 8-n = (7-n)+1 by omega] at spec
    intro j lo hi
    simp only [direct,Array.getElem?_setIfInBounds,level_count]
    split
    next eq =>
      subst j
      rw [ite_eq_left hi,grow_eq cap hi spec]
    next => exact done j (by omega) hi

theorem direct_eq (cap : Covers B w) :
    direct B w 8 = make (Cache.build 10) B w := by
  have done := built cap (by decide : 8 ≤ 8)
  apply Array.ext_getElem?
  intro j
  by_cases early : j < 8
  · rw [done _ (by omega) early,make,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_range early]
    rfl
  · rw [Array.getElem?_eq_none (by rw [level_count]; omega),
      Array.getElem?_eq_none (by simp [make]; omega)]

theorem correct (cap : Covers B w) :
    Correct B (lookup (direct B w 8) B) := by
  rw [direct_eq cap]
  exact prepared cap

end RCompress.PrefixCode.Threshold.Slice
