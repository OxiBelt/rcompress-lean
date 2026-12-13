import RCompress.Cost.CommandLimit

namespace RCompress.Brotli.Limit
open Wire

def extra (p : Distances) := if p.large then 61 else 24
def referenceBits (p : Distances) := 69+extra p
def fullCommand (p : Distances) := 93+referenceBits p

theorem extraLimit {p : Distances} {i : Nat} (good : p.allowed i) : p.bits i ≤ extra p := by
  cases large : p.large with
  | false =>
    have cap := p.bit_limit good
    simpa [Distances.cap,extra,large] using cap
  | true =>
    rw [extra,large,ite_eq_left rfl]
    rcases good.2 with e|low|max
    · simp [e] at large
    · simp [Distances.bits,low]
    · by_cases upper : 62 ≤ p.bits i
      · have huge := Nat.pow_le_pow_right (by decide : 0 < 2) upper
        have height := Nat.mul_le_mul_right (2^p.bits i) (show 2 ≤ 2+p.row i%2 by omega)
        have scale : 0 < p.scale := Nat.two_pow_pos _
        have weight := Nat.le_mul_of_pos_right
          ((2+p.row i%2)*2^p.bits i - 4 + (2^p.bits i-1)) scale
        rw [Distances.fromExtra] at max
        omega
      · omega

theorem distance {p : Distances} {i n : Nat} {h : Recent} {bs r : Bits}
    (hit : (p.distance h i).run bs = some (n,r)) : bs.length ≤ extra p + r.length := by
  rw [Distances.distance] at hit;split at hit
  next good =>
    rw [Grammar.run_bind] at hit
    obtain ⟨⟨_,_⟩,value,last⟩ := Option.bind_eq_some_iff.mp hit
    have := (field value).2
    have := extraLimit good
    dsimp only at last
    split at last
    · cases last;omega
    · contradiction
  next => contradiction

variable {s a : Category} {c : Coding} {bs r : Bits} {cmd : Command}
  {t : ContextTables} {ins : Inserted} {h : Recent} {v : Reference}

theorem refBits (books : Table c) (ok : BoundedCat s)
    (hit : (reference t c s h cmd ins).run bs = some ((v,a),r)) :
    bs.length ≤ referenceBits c.params+r.length ∧ BoundedCat a := by
  unfold reference at hit
  split at hit
  · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,Option.bind_eq_some_iff,
      Prod.exists] at hit
    obtain ⟨_,_,cost,_,_,mode,eq⟩ := hit
    cases eq
    obtain ⟨_,rfl⟩ := require_iff.mp mode
    have := distance cost
    exact ⟨by rw [referenceBits];omega,ok⟩
  · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,Option.bind_eq_some_iff,
      Prod.exists] at hit
    obtain ⟨_,_,req,_,_,tree,_,_,tag,_,_,cost,_,_,mode,eq⟩ := hit
    cases eq
    obtain ⟨_,rfl⟩ := require_iff.mp mode
    obtain ⟨le,live⟩ := switched ok req
    obtain ⟨bound,rfl⟩ := fromMap books.distances tree
    have := word bound tag
    have := distance cost
    exact ⟨by rw [referenceBits];omega,live⟩

end RCompress.Brotli.Limit
