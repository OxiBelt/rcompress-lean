import RCompress.Cost.FlatSpan

namespace RCompress.Brotli.Run.FlatCost
open Wire PrefixCode Collapse

variable {es ws : List Nat} {s d limit : Nat} {ops : List Op} {code c : Code} {t : Repetition}
  {xs : Bits}

theorem spelling (pos : 0 < d) (hi : d ≤ 15) (skip : s ≤ 3) (len : s+es.length ≤ 18)
    (built : buildCL s es = some code)
    (on : Supported code ops) (run : Expands {} ops (flat d) t) :
    optimum d ≤ (witness s es code ops).length := by
  rw [witness,List.length_append,List.length_append,low_length]
  rcases alternatives built with all|completeCode
  · have := upper d;have := fields_cost es;omega
  obtain ⟨fit,full,rfl⟩ := complete_inv completeCode
  let aux := placeLengths (List.replicate s 0 ++ es)
  let p := width aux d
  let q := width aux 16
  have word16 : tag d = 16 := by simp [tag,Nat.ne_of_gt pos]
  have extra : extraBits d = 0 := by unfold extraBits;split <;> first | omega | split <;> omega
  obtain ⟨l,k,counts,mix,low⟩ := summarize (w := d) (n := 2^d) run (Nat.two_pow_pos _)
    (by decide) (by simp [fresh])
  rw [word16] at mix
  have cover : 2^d ≤ l+capacity 4 k := by
    have cap : 2^d-l ≤ capacity 4 k := (mix.bound (by decide)).2.2
    omega
  have must (diff : d ≠ 8) : 1 ≤ l := by
    simpa [minimum,Nat.ne_of_gt pos,diff] using low
  obtain ⟨direct,repeatTag⟩ := usedLetters on counts
  change (0 < l → 0 < p) at direct
  rw [word16] at repeatTag
  change (0 < k → 0 < q) at repeatTag
  rw [counts.wire,word16,extra,Nat.add_zero]
  change _ ≤ _ + ((word .shorterFirst aux d).length*l +
    ((word .shorterFirst aux 16).length+2)*k)
  rw [book_size,book_size,Nat.add_mul]
  change _ ≤ _ + (p*l + (q*k+2*k))
  obtain ⟨fees,lower⟩ := charge es
  by_cases zero : k = 0
  · subst k
    rw [capacity] at cover
    have enough := Nat.le_mul_of_pos_left l (direct (by have := Nat.two_pow_pos d;omega))
    have small : Aux.Small es := by
      intro i hi
      have mem := (Aux.rearrange (ds := List.replicate s 0 ++ es) (by simpa using len)).mem_iff.mpr
        (List.mem_append_left _ (List.mem_append_right _ hi))
      exact Nat.lt_succ_of_le (fit.2 _ mem)
    have value : Aux.area es = 32 := (Aux.occupancy len small).2.symm.trans full
    have := direct_fee d
    omega
  have cap : 8 < s+es.length := through (repeatTag (by omega)) (by decide)
  let m := if 7 ≤ d ∧ d ≠ 8 then 7 else 6
  have size : m ≤ es.length := by
    unfold m;split
    next big =>
      have early := earliest hi big.1
      have active := through (d := d) (direct (must big.2)) (by omega)
      omega
    next => omega
  have short := letter (repeatTag (by omega)) (show 0 < k by omega)
  have penalties : penalty p + penalty q ≤ above es := by
    rw [← sent len]
    exact two_fees aux (show d ≠ 16 by omega)
  have bound : optimum d ≤ 2+2*m+l+3*k+(if d = 8 then 2 else 4) := arithmetic d l k (by omega) must cover
  by_cases eight : d = 8
  · rw [ite_eq_left eight] at bound
    by_cases pos : 0 < l
    · have := Nat.le_mul_of_pos_left l (direct pos);omega
    · omega
  · rw [ite_eq_right eight] at bound
    have := letter (direct (must eight)) (must eight)
    omega

theorem complex_bound (pos : 0 < d) (hi : d ≤ 15) (skip : s ≤ 3) (same : Aux.Has c (flat d))
    (read : (complex limit s).run xs = some (c,[])) : optimum d ≤ 2+xs.length := by
  rw [complex,Grammar.run_bind] at read
  obtain ⟨⟨code,data⟩,first,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨es,len,_,built,rfl⟩ := length_inverse first
  dsimp only at more
  rw [Grammar.run_bind] at more
  obtain ⟨⟨ys,rest⟩,got,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨made,rfl⟩ := require done
  have closed : Closed (flat d) := by simp [Closed,flat,List.getLast?_replicate,Nat.ne_of_gt pos]
  have eq := Aux.unique closed (Aux.lengths_stop got).2 (Aux.widths_eq same made)
  subst ys
  obtain ⟨_,ops,t,run,on,rfl⟩ := inverse got
  have result := spelling pos hi skip (by omega : s+es.length ≤ 18) built on run
  simp only [witness,List.length_append,low_length] at result
  simp only [List.length_append,List.length_nil];omega

end RCompress.Brotli.Run.FlatCost
