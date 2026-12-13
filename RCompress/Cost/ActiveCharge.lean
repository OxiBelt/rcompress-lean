import RCompress.Cost.BoundedSize

namespace RCompress.Zstd.FSE
open Wire

/-- Lower bounds for the bits of nonzero frequencies alone. -/
structure Active (mass symbols bits : Nat) : Prop where
  fit : symbols ≤ mass
  present : 0 < mass → 0 < symbols
  each : symbols ≤ bits
  last : 2*symbols ≤ bits+1
  pair : 2 ≤ mass → symbols+1 ≤ bits
  triple : 4 ≤ mass → symbols+2 ≤ bits
  initial : 32 ≤ mass → 2 ≤ symbols →
    2*symbols+2 ≤ bits ∧ 7 ≤ bits ∧ (3 ≤ symbols → 9 ≤ bits)

variable {n x a b m : Nat} {bs : Bits} {ps : Distribution}

theorem Active.add (pos : 0 < n) (used : 0 < (frequency x).natAbs)
    (h : FieldUse n x b) (tail : Active (n-(frequency x).natAbs) a m) :
    Active n (a+1) (b+m) := by
  obtain ⟨fits,_,each,last,two,three,_⟩ := tail
  obtain ⟨one,strong,_,few,big⟩ := h
  constructor
  · omega
  · omega
  · omega
  · by_cases hi : 2 ≤ n
    · have := strong hi;omega
    · omega
  · intro high;have := strong high;omega
  · intro high;rcases few high with pay|remain
    · omega
    · have := two remain;have := strong (by omega);omega
  · intro high multiple
    rcases big high with pay | ⟨pay,remain⟩
    · omega
    · have := three remain;omega

def distinct (ps : Distribution) := (ps.filter (· != 0)).length

theorem Counts.splitBill (ok : Counts n ps bs) :
    ∃ cost z, Active n (distinct ps) cost ∧ ps.length ≤ distinct ps + 3*z ∧
      cost + 2*z + (if z = 0 then 0 else 2) ≤ bs.length := by
  induction ok with
  | done =>
    exact ⟨0,0,⟨Nat.le_refl _,by simp,Nat.le_refl _,by decide,by simp,by simp,by simp⟩,
      Nat.le_refl _,Nat.le_refl _⟩
  | @nonzero n x a b ps pos nz head _ ih =>
    obtain ⟨m,z,cost,len,discount⟩ := ih
    have consumed := (frequency_bound n x pos head.1 nz).1
    have on : frequency x ≠ 0 := by intro eq;rw [eq] at consumed;contradiction
    have count : distinct (frequency x::ps) = distinct ps+1 := by simp [distinct,on]
    rw [count,List.length_cons,List.length_append]
    exact ⟨a.length+m,z,Active.add pos consumed (fieldUse pos head) cost,by omega,by omega⟩
  | @skip n k a b c ps pos head zeros _ ih =>
    obtain ⟨m,z,cost,len,discount⟩ := ih
    have tag := (fieldUse pos head).skip rfl
    obtain ⟨u,yes,read,slots⟩ := zeroGroups zeros
    have count : distinct (List.replicate (k+1) 0 ++ ps) = distinct ps := by
      simp [distinct]
    rw [count,List.length_append,List.length_append,List.length_append,List.length_replicate]
    exact ⟨m,u+z,cost,by omega,by split <;> omega⟩

end RCompress.Zstd.FSE
