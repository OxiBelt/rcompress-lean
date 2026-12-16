import RCompress.Algorithms.Waves.DyadicJump

namespace RCompress.LZ.Wave.Local.Skip

def longest (m cap : Nat) : List Level → Nat
  | [] => 0
  | x::xs =>
    if x.span ≤ cap ∧ x.fields &&& m = 0 then
      x.span + longest (m <<< x.span) (cap-x.span) xs
    else longest m cap xs

theorem combine (p m x y : Nat) :
    Clear p m (x+y) ↔ Clear p m x ∧ Clear p (m <<< x) y := by
  rw [clear,clear,clear]
  constructor
  · intro all
    refine ⟨fun j lt => all _ (by omega),?_⟩
    intro j lt
    rw [← Nat.shiftLeft_add]
    exact all _ (by omega)
  · rintro ⟨a,b⟩ j lt
    by_cases small : j < x
    · exact a j small
    · rw [show m <<< j = (m <<< x) <<< (j-x) by
        rw [← Nat.shiftLeft_add,Nat.add_sub_of_le (by omega)]]
      exact b _ (by omega)

theorem best (p m cap n : Nat) :
    let k := longest m cap (ladder p n)
    Safe p m cap k ∧ k < 2^n ∧ ∀ l, Safe p m cap l → l < 2^n → l ≤ k := by
  induction n generalizing m cap with
  | zero => exact ⟨safe_zero ..,show 0 < 1 by decide,fun _ _ h => Nat.le_of_lt_succ h⟩
  | succ n ih =>
    rw [layers]
    simp only [longest,Nat.pow_succ]
    split
    next valid =>
      change Safe p m cap (2^n) at valid
      obtain ⟨⟨size,free⟩,tiny,more⟩ := ih (m <<< 2^n) (cap-2^n)
      have yes := valid.1
      refine ⟨⟨by omega,(combine ..).mpr ⟨valid.2,free⟩⟩,by omega,?_⟩
      intro l ok lt
      by_cases low : l < 2^n
      · omega
      · have cover := ok.2
        rw [← Nat.add_sub_of_le (show 2^n ≤ l by omega),combine] at cover
        have bound := more (l-2^n) ⟨Nat.sub_le_sub_right ok.1 _,cover.2⟩ (by omega)
        omega
    next no =>
      change ¬Safe p m cap (2^n) at no
      obtain ⟨ok,lt,more⟩ := ih m cap
      refine ⟨ok,by omega,?_⟩
      intro l yes _
      exact more l yes (Nat.lt_of_not_ge (fun le => no (yes.shorter le)))

end RCompress.LZ.Wave.Local.Skip
