import RCompress.Formats.Deflate.Learned.LearnedRunSpread

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

def place (f : Bool) (w k : Nat) : List Token :=
  if f then Token.lit 0 :: spread w k (70-10*k) else
    match k with
    | 0 => lits 70
    | i+1 => Token.copy 1 10 :: spread w i (70-10*(i+1))

theorem prefixZeros {h n l : Nat} {ts : List Token}
    (valid : Expands limits (zeros (h+l)) ts (zeros n)) :
    Expands limits (zeros h) (lits l++ts) (zeros (l+n)) := by
  induction l generalizing h with
  | zero => simpa [lits] using valid
  | succ l ih =>
    have rest := ih (h := h+1) (by rwa [show h+1+l = h+(l+1) by omega])
    have pre : zeros h ++ [0] = zeros (h+1) := by unfold zeros;rw [List.replicate_succ' (n := h)]
    rw [← pre] at rest
    rw [lits,List.replicate_succ,List.cons_append,Nat.succ_add,show zeros (l+n).succ = 0::zeros (l+n) from List.replicate_succ]
    exact .cons (first := [0]) rfl rest

theorem spread_source (w k m h : Nat) (pos : 0 < h) :
    Expands limits (zeros h) (spread w k m) (zeros (10*k+m)) := by
  induction k generalizing h m with
  | zero => simpa [spread,zeros,lits] using literals limits (zeros h) (zeros m)
  | succ k ih =>
    let d := min m (w-1)
    rw [spread,show 10*(k+1)+m = d+(10+(10*k+(m-d))) by omega]
    apply prefixZeros
    have rest := ih (m-d) (h+d+10) (by omega)
    change Expands limits (zeros (h+d)) _ _
    rw [show zeros (h+d+10) = zeros (h+d) ++ zeros 10 from
      List.replicate_append_replicate.symm] at rest
    rw [show zeros (10+(10*k+(m-d))) = zeros 10 ++ zeros (10*k+(m-d)) from
      List.replicate_append_replicate.symm]
    exact .cons ⟨by decide,List.length_replicate,Direct.Shape.zeros (by decide) (by omega) 10⟩ rest

theorem spread_valid (w k m : Nat) :
    Allowed (spread w k m) ∧ count (spread w k m) = k := by
  have prepend (l : Nat) (ts : List Token) (valid : Allowed ts) :
      Allowed (lits l ++ ts) ∧ count (lits l ++ ts) = count ts := by
    induction l with
    | zero => exact ⟨valid,rfl⟩
    | succ n ih =>
      rw [lits,List.replicate_succ,List.cons_append,Allowed,List.forall_mem_cons,count]
      exact ⟨⟨.inl rfl,ih.1⟩,ih.2⟩
  induction k generalizing m with
  | zero =>
    have ok := prepend m [] (by simp [Allowed])
    rw [List.append_nil] at ok
    exact ok
  | succ k ih =>
    let l := min m (w-1)
    obtain ⟨good,eq⟩ := ih (m-l)
    have valid : Allowed (.copy 1 10 :: spread w k (m-l)) := by
      rw [Allowed,List.forall_mem_cons]
      exact ⟨.inr rfl,good⟩
    have ok := prepend l _ valid
    rw [count,eq] at ok
    exact ok

theorem generated (f : Bool) (w : Nat) {k : Nat} (le : k ≤ 7) :
    Expands limits (history f) (place f w k) (zeros (size f)) ∧
      Allowed (place f w k) ∧ count (place f w k) = k := by
  cases f with
  | true =>
    have available := spread_source w k (70-10*k) 1 (by decide)
    rw [show 10*k+(70-10*k) = 70 by omega] at available
    have ⟨ok,eq⟩ := spread_valid w k (70-10*k)
    refine ⟨Expands.cons (first := [0]) (rest := zeros 70) rfl available,?_,eq⟩
    change Allowed (.lit 0 :: spread w k (70-10*k))
    rw [Allowed,List.forall_mem_cons]
    exact ⟨.inl rfl,ok⟩
  | false =>
    cases k with
    | zero =>
      have valid := source false (k := 0) (by decide)
      exact ⟨valid,spread_valid w 0 70⟩
    | succ k =>
      let m := 70-10*(k+1)
      have avail := spread_source w k m 11 (by decide)
      have ⟨ok,eq⟩ := spread_valid w k m
      rw [show 10*k+m = 60 by omega] at avail
      refine ⟨Expands.cons (first := zeros 10) (rest := zeros 60) ?_ avail,?_,?_⟩
      · exact ⟨by decide,List.length_replicate,Direct.Shape.zeros (by decide) (by decide : 1 ≤ 1) 10⟩
      · change Allowed (.copy 1 10 :: spread w k m)
        rw [Allowed,List.forall_mem_cons]
        exact ⟨.inr rfl,ok⟩
      · exact congrArg Nat.succ eq

end RCompress.Deflate.Learned.Run
