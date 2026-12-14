import RCompress.Cost.FloorCosts
import RCompress.Cost.FloorLeaves

namespace RCompress.Deflate.Dynamic.Floor
open Wire PrefixCode

def minimumCharge (t : Nat) := if t = 2 then 24 else if t = 3 then 28 else
  if t = 4 then 33 else if t = 5 then 40 else 49

theorem charges {t d r l z c : Nat} (low : 2 ≤ t)
    (first : 0 < d) (two : 2 ≤ l) (base : 2^t ≤ d+6*r)
    (condition : 2*2^t ≤ d+6*r ∨ 0 < z ∨ 3 ≤ l)
    (paid : exposure d r l z c) (short : c < 50) : minimumCharge t ≤ c := by
  by_cases big : 7 ≤ t
  · have many := Nat.pow_le_pow_right (n := 2) (by decide) big
    unfold exposure at paid;omega
  by_cases six : t = 6
  · subst t;unfold exposure at paid;change 49 ≤ c;omega
  apply bound (k := 2^t) first two base condition paid
  have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem trailing {p : Prices} {ll dd : List Nat} {bits : Nat} {s : Totals}
    (paid : Bill p none (ll++dd) bits s) (enough : 257 ≤ ll.length)
    (ddLive : 1 ≤ dd.length) (stop : 0 < width ll 256) (short : bits < 50)
    (empty : support dd = 0) :
    0 < s.zeros ∨ 3 ≤ s.longs := by
  have first : dd[0]? = some 0 := by
    have nz : 0 < dd.length := ddLive
    have low := List.countP_eq_zero.mp empty dd[0] (List.getElem_mem ..)
    simp only [decide_eq_true_eq] at low
    rw [List.getElem?_eq_getElem nz,show dd[0] = 0 by omega]
  have after : (ll++dd)[ll.length]? = some 0 := by
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,first]
  have atI : 0 < width (ll++dd) 256 := by
    rw [width,List.getElem?_append_left (by omega)];exact stop
  by_cases z : s.zeros = 0
  · have := paid.barrier _ _ (by omega) atI after z;omega
  · omega

theorem manyLeaves {m : Metadata} {ll dd : List Nat} {bs : Bits}
    (path : Widths m.alphabet none (ll++dd) bs)
    (legal : Legal .complete ll dd) (tiny : m.fields.length < 8) :
    64 ≤ bs.length := by
  let t := 10-m.fields.length/2
  have low : 7 ≤ t := by unfold t;omega
  have hi : t ≤ 15 := by unfold t;omega
  obtain ⟨s,paid⟩ := recorded (m := m) path
  have nonempty := sizePos legal.1
  have start := (leaves (by omega : 2 ≤ t) hi (List.forall_mem_append.mp (height path)).1
    legal.2.1).resolve_left (by omega)
  have more : support (ll++dd) = support ll + support dd := List.countP_append
  have le := paid.active
  have one := (account paid.live.1).1
  have rep := (account paid.live.2.1).1
  have charge := paid.price
  have many := Nat.pow_le_pow_right (n := 2) (by decide) low
  rw [Totals.bill,Nat.mul_add,one,rep] at charge;omega

theorem threshold {m : Metadata} {ll dd : List Nat} {bs : Bits}
    (path : Widths m.alphabet none (ll++dd) bs)
    (legal : Legal .complete ll dd) (enough : 257 ≤ ll.length) (ddLive : 1 ≤ dd.length)
    (little : m.fields.length < 18) (short : bs.length < 50) :
    minimumCharge (10-m.fields.length/2) ≤ bs.length := by
  let t := 10-m.fields.length/2
  have lo : 2 ≤ t := by unfold t;omega
  have hi : t ≤ 15 := by unfold t;omega
  obtain ⟨s,paid⟩ := recorded (m := m) path
  obtain ⟨left,right⟩ := List.forall_mem_append.mp (height path)
  have nonempty := sizePos legal.1
  have start := (leaves lo hi left legal.2.1).resolve_left (by omega)
  have more : support (ll++dd) = support ll + support dd := List.countP_append
  have first := paid.entry rfl (by omega)
  have budget := paid.capacity
  rw [List.length_append] at budget
  have two : 2 ≤ s.longs := by omega
  have le := paid.active
  refine charges (t := t) lo first two (by omega) ?_ (premium (capacity m) paid.live paid.price first two) short
  rcases leaves lo hi right legal.2.2 with empty|full
  · exact .inr (trailing paid enough ddLive legal.1 short empty)
  · left;omega

end RCompress.Deflate.Dynamic.Floor
