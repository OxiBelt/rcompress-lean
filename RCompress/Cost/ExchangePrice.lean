import RCompress.Algorithms.Exchange

namespace RCompress.Zstd.Huffman.Exchange
open PrefixCode

variable {ls : List Nat} {i j : Nat}

theorem Move.cost (ok : Move ls i j) (xs : List Nat) :
    bill (swap ls i j) xs + width ls i * xs.count i + width ls j * xs.count j =
    bill ls xs + width ls j * xs.count i + width ls i * xs.count j := by
  induction xs with
  | nil => simp [bill]
  | cons x xs ih =>
    simp only [bill,List.map_cons,List.sum_cons,List.count_cons,ok.atIndex,Nat.mul_add] at *
    by_cases left : i = x
    · subst x
      simp [ok.different]
      omega
    by_cases right : j = x
    · subst x
      simp [ok.different,ok.different.symm]
      omega
    simp [left,right,Ne.symm left,Ne.symm right]
    omega

theorem paid (ls : List Nat) (d : Nat) :
    Dyadic.charged (Training.spell ls d) = (ls.take (ls.length-3)).map (asWidth d) := by
  rw [Dyadic.charged,Training.spell,List.length_map,List.length_dropLast,
    List.dropLast_eq_take,List.map_take,List.take_take,Nat.min_eq_left (by omega),List.map_take,
    Nat.sub_sub]

theorem sum_replace (ls : List Nat) (n : Nat) (i : Nat) (live : i < ls.length) :
    (ls.set i n).sum + ls[i] = ls.sum + n := by
  induction ls generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => simp;omega
    | succ i =>
      simp only [List.set,List.sum_cons,List.getElem_cons_succ]
      have := ih i (Nat.lt_of_succ_lt_succ live)
      omega

theorem Move.charge (ok : Move ls i j) (prices : List Nat) (d : Nat) :
    Dyadic.cost prices (Training.spell (swap ls i j) d) +
        width prices (asWidth d (width ls i)) =
      Dyadic.cost prices (Training.spell ls d) + width prices (asWidth d (width ls j)) := by
  have inside : i < (ls.take (ls.length-3)).length := by rw [List.length_take];have := ok.paid;omega
  let xs := ((ls.take (ls.length-3)).map (asWidth d)).map (width prices)
  have idx : i < xs.length := by simpa only [xs,List.length_map]
  have atI : xs[i] = width prices (asWidth d (width ls i)) := by
    simp [xs,width,List.getElem?_eq_getElem (width_pos ok.left)]
  rw [Dyadic.cost,Dyadic.cost,Exchange.paid,Exchange.paid,size,swap,List.take_set_of_le ok.free,
    List.take_set,bill,bill,List.map_set,List.map_set,← atI]
  exact sum_replace xs _ i idx

end RCompress.Zstd.Huffman.Exchange
