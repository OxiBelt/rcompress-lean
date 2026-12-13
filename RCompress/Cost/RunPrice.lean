import RCompress.Formats.Zstd.FSE.RunDelay

namespace RCompress.Zstd.FSE.Fields
open Wire Online

def common (r : Rates) (c : FieldCursor) :=
  (count c).single*r.pair + (potential c)*r.byte

def offline (r : Rates) (c : FieldCursor) :=
  min (r.price (visits c) 0) (r.price (count c).single (count c).full)

def charge (r : Rates) (t : Nat) (c : FieldCursor) :=
  r.price (tally (4*t) c).single (tally (4*t) c).full

variable {r : Rates} {D : Nat}

theorem exchange (discount : D+r.byte = 4*r.pair) (a b : Nat) :
    (4*a)*r.pair+b*r.byte = (a+b)*r.byte+D*a := by
  rw [Nat.mul_comm 4 a,Nat.mul_assoc,← discount,Nat.mul_add,Nat.add_mul,Nat.mul_comm D];omega

theorem splitCost (discount : D+r.byte = 4*r.pair) (t : Nat) (c : FieldCursor) :
    charge r t c = common r c + excess r.start D t (potential c) := by
  rw [charge,formula,Rates.price]
  dsimp only
  rw [Nat.add_mul,Nat.add_assoc ((count c).single*r.pair),exchange discount,
    show min t (potential c) + (potential c-t) = potential c by omega]
  unfold common excess
  by_cases short : potential c ≤ t
  · rw [ite_eq_left short,ite_eq_left (by omega : potential c-t = 0),Nat.min_eq_right short];omega
  · rw [ite_eq_right short,ite_eq_right (by omega : potential c-t ≠ 0),
      Nat.min_eq_left (by omega : t ≤ potential c)];omega

theorem firstCost (discount : D+r.byte = 4*r.pair) (c : FieldCursor) :
    r.price (visits c) 0 = common r c + D*potential c := by
  have size := (full c).shape.2
  rw [(counted c).1] at size
  simp only [Rates.price,← size,Nat.zero_mul,↓reduceIte,Nat.add_zero,Nat.add_mul,common]
  have eq := exchange discount (potential c) 0
  simp only [Nat.zero_mul,Nat.add_zero] at eq;omega

theorem optimum (discount : D+r.byte = 4*r.pair) (c : FieldCursor) :
    offline r c = common r c + oracle r.start D (potential c) := by
  rw [offline,firstCost discount,(counted c).1]
  by_cases yes : potential c = 0
  · simp [Rates.price,common,oracle,yes]
  · simp only [common,Rates.price,yes,↓reduceIte,oracle];omega

theorem atMostTwice (discount : D+r.byte = 4*r.pair) (a : 0 < r.start) (d : 0 < D)
    (c : FieldCursor) :
    charge r (threshold r.start D) c + common r c ≤ 2*offline r c := by
  rw [splitCost discount,optimum discount]
  have := ratio a d (potential c)
  omega

theorem minimumProof (r : Rates) (c : FieldCursor) :
    (∃ p b, Mix c p b ∧ r.price p b = offline r c) ∧
      ∀ p b, Mix c p b → offline r c ≤ r.price p b := by
  refine ⟨?_,fun _ _ ok => corners r ok⟩
  unfold offline
  rcases Nat.le_total (r.price (visits c) 0) (r.price (count c).single (count c).full) with h|h
  · exact ⟨_,_,pairs c,(Nat.min_eq_left h).symm⟩
  · exact ⟨_,_,full c,(Nat.min_eq_right h).symm⟩

end RCompress.Zstd.FSE.Fields
