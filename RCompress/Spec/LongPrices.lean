import RCompress.Cost.BatchTotal

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

def billAt (r s d l : Nat) := bill (repeated r s l d) 0
def permits (r s d n l : Nat) := Legal (repeated r s l d) 0 false n

variable {r s d n l k : Nat} {c : Counts}

theorem change (ok : permits r s d n l c) (present : 0 < k ∨ c.t = 0) :
    permits r s d n k c := by
  simp only [permits,Legal,show ∀ t, repeated r s t d 0 = d from fun _ => rfl,
    show ∀ t, repeated r s t d 16 = r from fun _ => rfl,
    show ∀ t, repeated r s t d 17 = s from fun _ => rfl,
    show ∀ t, repeated r s t d 18 = t from fun _ => rfl] at ok ⊢
  grind

theorem linear (r s d l k : Nat) (c : Counts) (order : k ≤ l) :
    billAt r s d l c = billAt r s d k c + c.t*(l-k) := by
  change c.d*d+c.r*(r+2)+c.s*(s+3)+c.t*(l+7) =
    c.d*d+c.r*(r+2)+c.s*(s+3)+c.t*(k+7)+_
  have price : c.t*(l+7) = c.t*(k+7)+c.t*(l-k) := by rw [← Nat.mul_add,show k+7+(l-k) = l+7 by omega]
  rw [price];omega

def ask (r s d n l : Nat) := Cut.rate (repeated r s l d) 0 false n

def Least (r s d n l x : Nat) :=
  (∃ c, permits r s d n l c ∧ billAt r s d l c = x) ∧
  ∀ c, permits r s d n l c → x ≤ billAt r s d l c

theorem specification (r s d n : Nat) {l x : Nat} (small : l ≤ 7) :
    ask r s d n l = some x ↔ Least r s d n l x := by
  rw [ask,Cut.rate_eq,rate]
  constructor
  · intro got
    obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp got
    refine ⟨⟨_,sound hit,rfl⟩,?_⟩
    intro z ok
    obtain ⟨_,same,le⟩ := minimum (p := repeated r s l d) small ok
    rw [hit] at same;cases same;exact le
  · rintro ⟨⟨z,ok,rfl⟩,best⟩
    obtain ⟨v,hit,le⟩ := minimum (p := repeated r s l d) small ok
    exact Option.map_eq_some_iff.mpr ⟨_,hit,Nat.le_antisymm le (best v (sound hit))⟩

end RCompress.Deflate.Describe.Number.Cache
