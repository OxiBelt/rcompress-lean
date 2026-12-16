import RCompress.Formats.Zstd.Reverse.DemandSynthesis

namespace RCompress.Zstd.Backward.Short
open RCompress.Zstd.Backward.Cost

variable {xs : List Tagged} {q : Cube} {k : Link}

theorem optimal (ok : Kinded q k) (hit : compile xs = some (q,k)) (live : adequate xs) :
    copies (build q k) ≤ copies xs ∧
    (build q k).length ≤ xs.length ∧ span (build q k) ≤ span xs := by
  obtain ⟨a,b,c,_⟩ := exact ok
  have minimum := bound xs
  rw [hit] at minimum
  rw [a,b,c]
  exact ⟨minimum,Cost.lower hit,Cost.source hit live⟩

def Attain (q : Cube) (k : Link) (matchesCap tokensCap lengthCap : Nat) :=
  ∃ xs, compile xs = some (q,k) ∧ adequate xs ∧ copies xs ≤ matchesCap ∧
    xs.length ≤ tokensCap ∧ span xs ≤ lengthCap

theorem budget {m t n : Nat} (ok : Kinded q k) :
    Attain q k m t n ↔ slots q ≤ m ∧ tokens q k ≤ t ∧ bytes q k ≤ n := by
  obtain ⟨a,b,c,valid⟩ := exact ok
  constructor
  · rintro ⟨xs,hit,live,mc,tc,nc⟩
    obtain ⟨x,y,z⟩ := optimal ok hit live
    rw [a] at x;rw [b] at y;rw [c] at z
    exact ⟨Nat.le_trans x mc,Nat.le_trans y tc,Nat.le_trans z nc⟩
  · rintro ⟨x,y,z⟩
    exact ⟨_,restores ok,valid,by rw [a];exact x,by rw [b];exact y,by rw [c];exact z⟩

theorem size (q : Cube) : slots q ≤ 3 := by
  have bit_bound (a : Option Nat) : bit a ≤ 1 := by unfold bit;split <;> decide
  have := bit_bound q.first
  have := bit_bound q.second
  have := bit_bound q.third
  unfold slots;omega

theorem sufficient (ok : Kinded q k) : Attain q k 3 4 10 := by
  rw [budget ok]
  have := size q
  unfold tokens bytes extra;split <;> omega

def challenge : Cube := ⟨some 1,some 2,some 1⟩

theorem necessary {m t n : Nat} :
    Attain challenge .same m t n ↔ 3 ≤ m ∧ 4 ≤ t ∧ 10 ≤ n :=
  budget (by trivial)

theorem obstructed (ok : Kinded q k) :
    ¬ Attain q k 3 3 10 ↔ slots q = 3 ∧ k = .same ∧ adjacent q = false := by
  rw [budget ok]
  have := size q
  unfold tokens bytes extra
  split <;> grind

end RCompress.Zstd.Backward.Short
