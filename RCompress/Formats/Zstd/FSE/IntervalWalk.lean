import RCompress.Formats.Zstd.FSE.Table

namespace RCompress.Zstd.FSE.Compact

/-- The next occurrence starts where this interval ends. Wrap once
    at the size of the state table and halve the stride. -/
def next (total : Nat) (a : Interval) : Interval :=
  let b := a.base + 2^a.width
  if b = total then ⟨a.width-1,0⟩ else ⟨a.width,b⟩

theorem advance (p : Split) (i : Nat) (inside : i+1 < p.count) :
    next p.total (p.span i) = p.span (i+1) := by
  by_cases first : i < p.wide
  · by_cases more : i+1 < p.wide
    · have short := Nat.mul_lt_mul_of_pos_right more (Nat.two_pow_pos (p.log+1))
      rw [Nat.succ_mul] at short
      simp only [Split.span,first,more,↓reduceIte,next,Split.total,Nat.succ_mul]
      rw [ite_eq_right (by omega),Nat.add_assoc]
    · have last : i+1 = p.wide := by omega
      simp only [Split.span,first,more,↓reduceIte,next,Split.total]
      rw [← last,Nat.succ_mul,Nat.add_assoc,ite_eq_left rfl]
      simp
  · have earlier : ¬i+1 < p.wide := by omega
    have under : i-p.wide+1 < p.narrow := by unfold Split.count at inside;omega
    have small := Nat.mul_lt_mul_of_pos_right under (Nat.two_pow_pos p.log)
    rw [Nat.succ_mul] at small
    simp only [Split.span,first,earlier,↓reduceIte,next,Split.total,Split.cut]
    rw [ite_eq_right (by omega),show i+1-p.wide = i-p.wide+1 by omega,Nat.succ_mul]

def move (size : Nat) (c : Cell) : Cell := ⟨c.symbol,next size c.interval⟩

def jumps (size : Nat) : Nat → Cell → Cell
  | 0, c => c
  | n+1, c => jumps size n (move size c)

theorem trajectory (p : Split) (s n i : Nat) (inside : i+n < p.count) :
    jumps p.total n ⟨s,p.span i⟩ = ⟨s,p.span (i+n)⟩ := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [jumps,move,advance p _ (by omega),ih (i+1) (by omega),show i+1+n = i+n.succ by omega]

theorem atRank {l mass n : Nat} (symbol : Nat) (atMost : n < mass) (lt : mass < 2^l) :
    jumps (2^l) n ⟨symbol,(Split.normalized l mass).span 0⟩ =
      ⟨symbol,(Split.normalized l mass).span n⟩ := by
  obtain ⟨count,total⟩ := Split.geometry (by omega : 0 < mass) lt
  have eq := trajectory (Split.normalized l mass) symbol n 0 (by omega)
  rwa [total,Nat.zero_add] at eq

end RCompress.Zstd.FSE.Compact
