import RCompress.Cost.QuoteArithmetic
import RCompress.Experiments.LineCases
import RCompress.Experiments.RepeatLimits
import RCompress.Experiments.ResidualLimit
import RCompress.Experiments.SixRows
import RCompress.Spec.HeaderColumns

namespace RCompress.Deflate.Describe.Pulse

def cost (d r n : Nat) :=
  if r = 0 then n*d else min (n*d) (r+2)

def tail (d r m : Nat) :=
  if m < 3 then m*d else m/6*cost d r 6 + cost d r (m%6)

def price (d r n : Nat) :=
  if d = 0 then none else some (d+tail d r n)

def row (d r n : Nat) : Line.Row :=
  ⟨n,n,6,d,Number.fullFee r 2⟩

theorem identity (d m : Nat) :
    m*d = m/6*(6*d) + m%6*d := by
  rw [← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod' m 6]

theorem shortest {d : Nat} (r : Nat) (live : 0 < d) (m : Nat) :
    Line.Fits (row d r m) (Line.formula (row d r m)) := by
  apply (Line.feasible (a := row d r m) (by decide : 3 ≤ 6) (Nat.le_refl _)).mpr
  exact ⟨⟨m,0⟩,by simp [Line.Fits,row,live]⟩

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse

variable {d r m : Nat}

theorem direct (live : 0 < d) (ordinary : Line.basic (row d r m)) :
    tail d r m = m*d := by
  have small : m%6*d ≤ 6*d := Nat.mul_le_mul_right d (by omega)
  by_cases none : r = 0
  · rw [tail]
    split
    · rfl
    · simpa [cost,none] using (identity d m).symm
  · have le : 6*d ≤ r+2 := by
      simp [Line.basic,row,Number.fullFee,live,none] at ordinary
      exact ordinary
    rw [tail]
    split
    · rfl
    · rw [cost,cost,ite_eq_right none,ite_eq_right none,Nat.min_eq_left le,
        Nat.min_eq_left (Nat.le_trans small le)]
      exact (identity ..).symm

theorem shorter (enabled : 0 < r) (live : 0 < d) (cheap : r+2 < 6*d) (m : Nat) :
    Line.charge (row d r m) (Line.formula (row d r m)) = tail d r m := by
  let a := row d r m
  have active : a.repeatFee = r+2 := by simp [a,row,Number.fullFee,Nat.ne_of_gt enabled]
  have gate : ¬ Line.basic a := by simp [Line.basic,a,row,Number.fullFee,Nat.ne_of_gt enabled];omega
  have low : Line.charge a (Line.narrow a (Line.whole a)) =
      m/6*(r+2) + m%6*d := by
    have rem : m-6*(m/6) = m%6 := by omega
    rw [Line.charge,active]
    simp [Line.narrow,Line.whole,a,row,rem,Nat.add_comm]
  have high : Line.charge a (Line.narrow a (Line.ceiling a)) = Line.ceiling a*(r+2) := by
    have cap := Line.upper (a := a) (by decide : 3 ≤ 6)
    rw [Line.charge,active,Line.narrow]
    simp [Nat.sub_eq_zero_of_le cap]
  have iffRound : Line.round a ↔ (m = 0 ∨ 3 ≤ m) ∧ r+2 < m%6*d := by
    rw [Line.round,active,Line.full_room (a := a) (by decide : 6 ≤ 6) (Nat.le_refl _)]
    simp [a,row,Nat.ne_of_gt live]
  change Line.charge a (Line.formula a) = _
  rw [Line.formula,Line.count,ite_eq_right gate,tail]
  by_cases tiny : m < 3
  · have no : ¬Line.round a := by
      rw [iffRound]
      rintro ⟨z|big,less⟩
      · rw [z] at less;simp at less
      · omega
    rw [ite_eq_right no,ite_eq_left tiny,low]
    simp [Nat.div_eq_of_lt (by omega : m < 6),Nat.mod_eq_of_lt (by omega : m < 6)]
  · simp only [ite_eq_right tiny,cost,ite_eq_right (Nat.ne_of_gt enabled),
      Nat.min_eq_right (Nat.le_of_lt cheap)]
    split
    next yes =>
      have hit := (iffRound.mp yes).2
      have nz : m%6 ≠ 0 := by intro h;rw [h] at hit;simp at hit
      rw [high,Nat.min_eq_right (Nat.le_of_lt hit)]
      have eq : Line.ceiling a = m/6+1 := by simp [Line.ceiling,Line.whole,a,row,nz]
      rw [eq,Nat.add_mul,Nat.one_mul]
    next no =>
      have le : m%6*d ≤ r+2 := Nat.le_of_not_gt fun h =>
        no (iffRound.mpr ⟨Or.inr (by omega),h⟩)
      rw [low,Nat.min_eq_left le]

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse

theorem exact {d : Nat} (live : 0 < d) (r m : Nat) :
    Line.charge (row d r m) (Line.formula (row d r m)) = tail d r m := by
  by_cases usual : Line.basic (row d r m)
  · rw [direct live usual,Line.formula,Line.count,ite_eq_left usual]
    simp [Line.charge,Line.narrow,row]
  · have positive : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro miss
      apply usual
      simp [Line.basic,row,Number.fullFee,miss]
    have fee : Number.fullFee r 2 = r+2 := by simp [Number.fullFee,Nat.ne_of_gt positive]
    have low : r+2 < 6*d := by
      apply Nat.lt_of_not_ge
      intro h
      exact usual (Or.inr ⟨live,by simpa [row,fee] using h⟩)
    exact shorter positive live low m

def counts (z : Line.Pick) : Number.Counts := ⟨1+z.singles,z.repeats,0,0⟩

variable {w m : Nat} {p : Prices} {z : Line.Pick} {c : Number.Counts}

theorem possible (live : 0 < p w) (ok : Line.Fits (row (p w) (p 16) m) z) :
    Number.Legal p w false (m+1) (counts z) := by
  simp only [Line.Fits,row,Number.enabled] at ok
  simp [Number.Legal,Number.Counts.least,Number.Counts.most,counts,live];omega

theorem unpack (positive : 0 < w) (ok : Number.Legal p w false (m+1) c) :
    0 < p w ∧ ∃ z, counts z = c ∧ Line.Fits (row (p w) (p 16) m) z := by
  obtain ⟨a,b,first,zero,active,r,_,_⟩ := ok
  simp only [Bool.false_eq_true,false_or] at first
  unfold Number.Counts.least at a
  unfold Number.Counts.most at b
  have s : c.s = 0 := by omega
  have t : c.t = 0 := by omega
  have seed : 1 ≤ c.d := by omega
  refine ⟨by omega,⟨c.d-1,c.r⟩,?_,?_⟩
  · cases c
    simp only [counts] at s t seed ⊢
    rw [Nat.add_sub_of_le seed,s,t]
  · simp only [Line.Fits,row,Number.enabled];omega

theorem bill (ok : Line.Fits (row (p w) (p 16) m) z) :
    Number.bill p w (counts z) = p w + Line.charge (row (p w) (p 16) m) z := by
  have allowed : z.repeats = 0 ∨ 0 < p 16 := by
    have := ok.2.2.2
    rwa [row,Number.enabled] at this
  simp only [Number.bill,Line.charge,row,counts,Nat.zero_mul,Nat.add_zero,
    Number.used_fee allowed,Nat.add_mul,Nat.one_mul]
  omega

end RCompress.Deflate.Describe.Pulse

namespace RCompress.Deflate.Describe.Pulse

variable {w : Nat}

theorem equivalent (positive : 0 < w) (small : w < 16) (p : Prices) (m : Nat) :
    rate p ⟨w,m⟩ = price (p w) (p 16) m := by
  have best := piece_best p none w (m+1)
  change (piece p none w (m+1)).map Quote.price = _
  rw [price]
  split
  next disabled =>
    cases hit : piece p none w (m+1) with
    | none => rfl
    | some q =>
      have valid := (best.sound _ hit).1
      have ok := Number.capture (seed := false) valid
      have := (unpack positive ok.1).1
      omega
  next enabled =>
    have live := Nat.pos_of_ne_zero enabled
    have real := shortest (p 16) live m
    obtain ⟨send,value⟩ := Number.achieves small (possible live real)
    obtain ⟨q,hit,upper⟩ := best.cover _ send
    rw [hit,Option.map_some]
    rw [value,bill real,exact live] at upper
    obtain ⟨valid,eq⟩ := best.sound q hit
    obtain ⟨ok,fee⟩ := Number.capture (seed := false) valid
    obtain ⟨_,v,same,pay⟩ := unpack positive ok
    have lower := (Line.best (a := row (p w) (p 16) m) (by decide : 3 ≤ 6)
      (Nat.le_refl _) pay).2
    rw [exact live] at lower
    rw [← same,bill pay] at fee
    exact congrArg some (Nat.le_antisymm upper (by omega))

end RCompress.Deflate.Describe.Pulse
