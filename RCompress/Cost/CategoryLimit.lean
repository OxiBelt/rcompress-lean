import RCompress.Cost.PrefixMaximum
import RCompress.Formats.Brotli.Maps

namespace RCompress.Brotli.Limit
open Wire

variable {bs r : Bits} {n : Nat}

theorem field {w : Nat} (ok : (Grammar.field w).run bs = some (n,r)) :
    n < 2^w ∧ bs.length = w+r.length := by
  obtain ⟨le,rfl⟩ := readLow_iff.mp ok
  exact ⟨le,by simp⟩

theorem bit {b : Bool} (ok : Grammar.bit.run bs = some (b,r)) : bs.length = 1+r.length := by
  obtain ⟨_,h,rfl⟩ := (Grammar.run_iff ..).mp ok
  change _ = [b] at h
  rw [h];simp [Nat.add_comm]

theorem few (ok : small.run bs = some (n,r)) : bs.length ≤ 11+r.length := by
  rw [small,Grammar.run_bind] at ok
  obtain ⟨⟨b,s⟩,read,more⟩ := Option.bind_eq_some_iff.mp ok
  have head := bit read
  dsimp only at more;split at more
  next =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨w,_⟩,size,tail⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at tail;rw [Grammar.run_bind] at tail
    obtain ⟨⟨_,_⟩,value,last⟩ := Option.bind_eq_some_iff.mp tail
    cases last
    have := field size
    have := field value
    omega
  next => cases more;omega

theorem word {c : Code} (bound : Short c 15) (ok : c.symbol.run bs = some (n,r)) :
    bs.length ≤ 15+r.length := by
  obtain ⟨_,rfl⟩ := Code.exact.mp ok
  rw [List.length_append];exact Nat.add_le_add_right (bound _) _

theorem bandSize {lo hi : Nat} {table : List Band} {i : Nat} {ok : Band.check lo hi table = true}
    (small : ∀ b ∈ table, b.width ≤ 24)
    (read : (band table ok i).run bs = some (n,r)) : bs.length ≤ 24+r.length := by
  obtain ⟨_,⟨b,atIndex,_,_,seen⟩,rfl⟩ := (Grammar.run_iff ..).mp read
  obtain ⟨_,rfl⟩ := field_iff.mp seen
  rw [List.length_append,low_length];exact Nat.add_le_add_right (small _ (List.mem_of_getElem? atIndex)) _

theorem count {c : Code} (bound : Short c 15)
    (ok : (blockCount c).run bs = some (n,r)) : bs.length ≤ 39+r.length := by
  rw [blockCount,Grammar.run_bind] at ok
  obtain ⟨⟨_,_⟩,tag,read⟩ := Option.bind_eq_some_iff.mp ok
  have len := word bound tag
  have tail := bandSize (by decide +kernel : ∀ b ∈ blockCounts, b.width ≤ 24) read
  omega

def BoundedCat (a : Category) :=
  1 ≤ a.size ∧ a.size ≤ 256 ∧ ∀ sw, a.codes = some sw → Short sw.types 15 ∧ Short sw.counts 15

def categoryBits := 11 + allowance 258 + allowance 26 + 39

theorem categoryRead {a : Category} (ok : category.run bs = some (a,r)) :
    bs.length ≤ categoryBits+r.length ∧ BoundedCat a := by
  rw [category,Grammar.run_bind] at ok
  obtain ⟨⟨m,y⟩,head,tail⟩ := Option.bind_eq_some_iff.mp ok
  have bound := few head
  obtain ⟨lo,hi⟩ := small_bounds head
  dsimp only at tail;split at tail
  · cases tail
    refine ⟨by unfold categoryBits allowance;omega,?_⟩
    simp [BoundedCat]
  · simp only [Grammar.run_bind] at tail
    obtain ⟨⟨_,_⟩,first,more⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨_,_⟩,second,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,tag,eq⟩ := Option.bind_eq_some_iff.mp last
    cases eq
    obtain ⟨left,types⟩ := unrestricted (by omega) (by omega) first
    obtain ⟨right,costs⟩ := unrestricted (by decide) (by decide) second
    have width := count costs tag
    refine ⟨?_,lo,hi,?_⟩
    · simp only [categoryBits,allowance] at *;omega
    · intro sw h;cases h;exact ⟨types,costs⟩

end RCompress.Brotli.Limit
