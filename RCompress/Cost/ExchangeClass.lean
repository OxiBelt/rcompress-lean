import RCompress.Cost.ExchangePrice

namespace RCompress.Zstd.Huffman.Exchange
open PrefixCode RCompress.Zstd.Huffman.Dyadic

/-- Price depends on the length and the multiset of charged weights.
    The terminal symbols need only be representable. -/
theorem equivalent {xs ys : List Nat} (sz : xs.length = ys.length)
    (eq : (charged xs).Perm (charged ys)) : budget xs = budget ys := by
  have hist (n : Nat) : histogram n (charged xs) = histogram n (charged ys) := by
    apply List.ext_getElem
    · simp
    · intro i u v
      have lt : i < n := by simpa using u
      have same := (frequency (charged xs) lt).trans ((eq.count_eq i).trans (frequency _ lt).symm)
      simpa only [width,List.getElem?_eq_getElem u,List.getElem?_eq_getElem v,
        Option.getD_some] using same
  have valued (ls : List Nat) : Dyadic.size ls xs = Dyadic.size ls ys := by
    have costed := (eq.map (width ls)).sum_nat
    rw [Dyadic.size,Dyadic.size,cost,cost,bill,bill,costed]
  have first : small xs = small ys := by rw [small,small,hist]
  have second : train xs = train ys := by rw [train,train,hist]
  rw [budget,budget,sz,(bestWire xs).2,(bestWire ys).2,first,second,
    valued (small ys),valued (train ys)]

variable {ls : List Nat} {i j p q : Nat}

theorem Move.group (a : Move ls i j) (b : Move ls p q)
    (left : width ls i = width ls p) (right : width ls j = width ls q) (d : Nat) :
    budget (Training.spell (swap ls i j) d) = budget (Training.spell (swap ls p q) d) := by
  apply equivalent
  · simp [Training.spell]
  rw [Exchange.paid,Exchange.paid,size,size,swap,swap,List.take_set_of_le a.free,
    List.take_set_of_le b.free,List.take_set,List.take_set]
  apply List.Perm.map
  have ai : i < (ls.take (ls.length-3)).length := by rw [List.length_take];have := a.paid;omega
  have bp : p < (ls.take (ls.length-3)).length := by rw [List.length_take];have := b.paid;omega
  apply List.perm_iff_count.mpr
  intro v
  have eq : ls[i]'(width_pos a.left) = ls[p]'(width_pos b.left) := by
    simpa only [width,List.getElem?_eq_getElem (width_pos a.left),
      List.getElem?_eq_getElem (width_pos b.left),Option.getD_some] using left
  rw [List.count_set ai,List.count_set bp,List.getElem_take,List.getElem_take,eq,right]

theorem fullLimit {a b : List Nat} (le : Dyadic.size (winner a) a ≤ Dyadic.size (winner b) b + 3)
    (len : a.length = b.length) : budget a ≤ budget b + 3 := by
  rw [budget,budget,len]
  split <;> first | omega | (split <;> omega)

/-- One charged weight changes. The trained body can gain at most
    four bits. The count header can gain at most two bytes. -/
theorem Move.limit (h : Move ls i j) {d : Nat} (depth : d ≤ 11)
    (live : ∀ w ∈ Training.spell ls d, w < 12) :
    budget (Training.spell ls d) ≤ budget (Training.spell (swap ls i j) d) + 3 := by
  let a := Training.spell ls d
  let b := Training.spell (swap ls i j) d
  let next := winner b
  have upper := header (train_ok a)
  have enough : Full next := (bestWire b).1
  have lower := minimumHeader enough
  have costed : Dyadic.cost (train a) a ≤ Dyadic.cost next a := Dyadic.optimal live enough
  have lt (x : Nat) : asWidth d x < 12 := by unfold asWidth;split <;> omega
  have u := prices enough (lt (width ls i))
  have v := prices enough (lt (width ls j))
  have diff : Dyadic.cost next b + width next (asWidth d (width ls i)) =
      Dyadic.cost next a + width next (asWidth d (width ls j)) := h.charge next d
  have billLimit : Dyadic.cost (train a) a ≤ Dyadic.cost next b + 4 := by omega
  apply fullLimit _ (by simp [Training.spell])
  rw [(bestWire a).2]
  apply Nat.le_trans (Nat.min_le_right ..)
  change Dyadic.size (train a) a ≤ Dyadic.size next b + 3
  rw [Dyadic.size,Dyadic.size]
  omega

end RCompress.Zstd.Huffman.Exchange
