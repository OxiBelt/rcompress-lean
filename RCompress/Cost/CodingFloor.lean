import RCompress.Cost.CodingLimit
import RCompress.Cost.BookFloor

namespace RCompress.Brotli.Limit.Floor
open Wire

variable {n k : Nat} {bs r : Bits} {c : Category}

theorem small_cost (ok : small.run bs = some (n,r)) : 1+r.length ≤ bs.length := by
  rw [small,Grammar.run_bind] at ok
  obtain ⟨⟨_,tail⟩,first,more⟩ := Option.bind_eq_some_iff.mp ok
  have len := bit first
  have short := Grammar.consumed more
  omega

theorem category_cost (ok : category.run bs = some (c,r)) :
    1+r.length ≤ bs.length ∧ 1 ≤ c.size := by
  have lo := (categoryRead ok).2.1
  rw [category,Grammar.run_bind] at ok
  obtain ⟨⟨_,tail⟩,first,more⟩ := Option.bind_eq_some_iff.mp ok
  have len := small_cost first
  have short := Grammar.consumed more
  exact ⟨by omega,lo⟩

theorem book_cost {cs : List Code} (count : 1 ≤ k)
    (got : (Grammar.many (prefixCode n) k).run bs = some (cs,r)) :
    min (4+alphabetBits n) 12 + r.length ≤ bs.length := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [Grammar.many,Grammar.run_bind] at got
    obtain ⟨⟨_,tail⟩,first,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,read,rfl⟩ := (Grammar.run_iff ..).mp first
    rw [List.length_append]
    exact Nat.add_le_add (Write.Train.facts read).1 (Grammar.consumed more)

theorem minimum {flag : Bool} {result : Categories × Coding}
    (got : (coding flag).run bs = some (result,r)) : 47+r.length ≤ bs.length := by
  simp only [coding,Grammar.run_bind] at got
  obtain ⟨⟨l,a⟩,lit,one⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨i,b⟩,tag,two⟩ := Option.bind_eq_some_iff.mp one
  obtain ⟨⟨d,y⟩,dist,three⟩ := Option.bind_eq_some_iff.mp two
  obtain ⟨⟨p,z⟩,post,four⟩ := Option.bind_eq_some_iff.mp three
  obtain ⟨⟨x,f⟩,direct,five⟩ := Option.bind_eq_some_iff.mp four
  obtain ⟨⟨modes,g⟩,array,six⟩ := Option.bind_eq_some_iff.mp five
  obtain ⟨⟨nl,h⟩,nlTag,seven⟩ := Option.bind_eq_some_iff.mp six
  obtain ⟨⟨lm,j⟩,litMap,eight⟩ := Option.bind_eq_some_iff.mp seven
  obtain ⟨⟨nd,v⟩,ndTag,nine⟩ := Option.bind_eq_some_iff.mp eight
  obtain ⟨⟨dm,o⟩,distMap,ten⟩ := Option.bind_eq_some_iff.mp nine
  obtain ⟨⟨ls,u⟩,literalTrees,eleven⟩ := Option.bind_eq_some_iff.mp ten
  obtain ⟨⟨is,w⟩,cmdTrees,twelve⟩ := Option.bind_eq_some_iff.mp eleven
  obtain ⟨⟨ds,tail⟩,distTrees,last⟩ := Option.bind_eq_some_iff.mp twelve
  dsimp only at last
  split at last
  next legal =>
    cases last
    obtain ⟨lc,lsize⟩ := category_cost lit
    obtain ⟨ic,isize⟩ := category_cost tag
    have dc := (category_cost dist).1
    have pc := (field post).2
    have xc := (field direct).2
    have mc : f.length = l.size*2+g.length := by
      obtain ⟨len,_,eq⟩ := readFields_iff.mp array
      change f = _ at eq
      rw [eq,List.length_append,putFields_len,len]
    have nt := small_cost nlTag
    have dt := small_cost ndTag
    have ignoreLit := Grammar.consumed litMap
    have ignoreDist := Grammar.consumed distMap
    have litFee : 12+u.length ≤ o.length := book_cost (small_bounds nlTag).1 literalTrees
    have cmdFee : 12+w.length ≤ u.length := book_cost isize cmdTrees
    have distFee := book_cost (small_bounds ndTag).1 distTrees
    let params := Distances.mk p (x*2^p) flag
    have count : 64 ≤ params.alphabet := by
      have high : 24 ≤ params.cap := by unfold Distances.cap;split <;> decide
      have scale : 1 ≤ params.scale := Nat.two_pow_pos _
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 high) scale
      rw [Distances.alphabet,Distances.afterDirect];omega
    have price : 6 ≤ alphabetBits params.alphabet := by
      have fits := alphabet_fits (Nat.lt_of_lt_of_le (by decide : 63 < 64) count)
      by_cases max : alphabetBits params.alphabet ≤ 5
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) max;omega
      · omega
    change min (4+alphabetBits params.alphabet) 12 + r.length ≤ w.length at distFee
    dsimp only at ic dc pc xc nt dt ignoreLit ignoreDist
    omega
  next => contradiction

end RCompress.Brotli.Limit.Floor
