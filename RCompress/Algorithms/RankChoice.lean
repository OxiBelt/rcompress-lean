import RCompress.Algorithms.RankStore

namespace RCompress.CRC.Pivot

/-- Data and fixed-width index bytes, excluding the object headers. -/
def billBytes (p : Plan) (words : Nat) := 4*(p.limit+1)+2*extent p+4*words
def price (p : Plan) := billBytes p (quick p)

theorem price_eq {p : Plan} (all : p.first = 0) : price p = (pack p).bytes := by
  rw [price,quick_eq all,footprint all];rfl

theorem declines {i j : Nat} (le : i ≤ j) (limit : Nat) (both : Bool) :
    price (reach 0 limit both j) ≤ price (reach 0 limit both i) := by
  have compare : extent (reach 0 limit both j) ≤ extent (reach 0 limit both i) :=
    Nat.div_le_div_left (Nat.add_le_add_right le 1) (Nat.zero_lt_succ i)
  have cost := relax le 0 limit both
  rw [price,price,quick_eq rfl,quick_eq rfl,billBytes,billBytes]
  change 4*(limit+1)+_+_ ≤ 4*(limit+1)+_+_
  omega

theorem last (limit : Nat) (both : Bool) : price (reach 0 limit both limit) = 4*(limit+1) := by
  have eq : extent (reach 0 limit both limit) = 0 := Nat.div_eq_of_lt (Nat.lt_succ_self _)
  rw [price,quick_eq rfl,empty,billBytes,eq]
  rfl

def select (limit : Nat) (both : Bool) (budget : Nat) : Option (Nat × Nat) :=
  if 4*(limit+1) ≤ budget then
    some (bisect (fun h => price (reach 0 limit both h) ≤ budget) 0 limit)
  else none

theorem none_iff (limit : Nat) (both : Bool) (budget : Nat) :
    select limit both budget = none ↔ ∀ i a, Suits (reach 0 limit both i) a →
      budget < billBytes (reach 0 limit both i) (cost limit a) := by
  rw [select]
  split
  next pass =>
    have eq := (achieved (reach 0 limit both limit)).2
    refine ⟨fun h => by contradiction,fun h => ?_⟩
    have e := h limit _ (achieved _).1
    change budget < billBytes _ (cost (reach 0 limit both limit).limit _) at e
    rw [eq,← quick_eq rfl,← price,last] at e
    omega
  next short =>
    refine ⟨fun _ _ _ _ => ?_,fun _ => rfl⟩
    simp only [billBytes,reach]
    omega

theorem fits {limit budget i k : Nat} {both : Bool}
    (got : select limit both budget = some (i,k)) :
    (pack (reach 0 limit both i)).bytes ≤ budget ∧
    (∀ j a, Suits (reach 0 limit both j) a →
      billBytes (reach 0 limit both j) (cost limit a) ≤ budget → i ≤ j) ∧
    (limit ≤ 258 → k ≤ 9) := by
  rw [select] at got
  split at got
  next enough =>
    have hit := Option.some.inj got
    let test := fun h => decide (price (reach 0 limit both h) ≤ budget)
    have ok := least (test := test) (fun a b h e => decide_eq_true
      (Nat.le_trans (declines h limit both) (of_decide_eq_true e)))
      (Nat.zero_le limit) (by simpa [test,last])
    unfold test at ok
    rw [hit] at ok
    refine ⟨?_,fun j a valid paid => ?_,fun small => ?_⟩
    · rw [← price_eq rfl]
      exact of_decide_eq_true ok.1
    · have min : quote (reach 0 limit both j) ≤ cost limit a := lower valid
      apply ok.2 j (Nat.zero_le _)
      apply decide_eq_true
      rw [price,quick_eq rfl,billBytes]
      unfold billBytes at paid
      omega
    · have le := tests test (Nat.zero_le limit) (k := 9) (by omega)
      unfold test at le
      rw [hit] at le
      exact le
  next => contradiction

end RCompress.CRC.Pivot
