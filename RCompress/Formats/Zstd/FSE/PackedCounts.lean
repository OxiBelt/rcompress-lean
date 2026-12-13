import RCompress.Formats.Zstd.FSE.WholeOnes
import RCompress.Formats.Zstd.FSE.LiveTable

namespace RCompress.Zstd.FSE.Fields
open Wire
open Compact (Entries entries)

variable {c d : FieldCursor} {n x : Nat} {bs rest : Bits}

theorem skipped (hit : skip 0 c = some (x,d)) :
    ∃ word, ZeroRun x word ∧ c.stream = word++d.stream := by
  rw [skip_eq] at hit
  obtain ⟨k,w,ok,eq,rfl⟩ := scalar_sound hit
  rw [Nat.zero_add];exact ⟨w,ok,eq⟩

theorem afterSkip (hit : skip 0 c = some (x,d)) : d.stream.length ≤ c.stream.length := by
  obtain ⟨_,_,eq⟩ := skipped hit;rw [eq,List.length_append];omega

theorem canSkip (ok : ZeroRun n bs) (eq : c.stream = bs++rest) :
    ∃ d, skip 0 c = some (n,d) ∧ d.stream = rest := by
  obtain ⟨_,hit,endAt⟩ := scalar_read ok eq 0
  rw [Nat.zero_add] at hit;rw [skip_eq];exact ⟨_,hit,endAt⟩

def loop (mass start : Nat) (rev : Entries) (c : FieldCursor) :
    Option (Nat × Entries × FieldCursor) :=
  if _openMass : mass = 0 then some (start,rev.reverse,c)
  else
    match first : bound (mass+1) c with
    | none => none
    | some (label,r) =>
      if label = 1 then
        match more : skip 0 r with
        | none => none
        | some (z,t) => loop mass (start+(z+1)) rev t
      else
        loop (mass-(frequency label).natAbs) (start+1) ((start,frequency label)::rev) r
termination_by c.stream.length
decreasing_by
  · exact Nat.lt_of_le_of_lt (afterSkip more) (progress first (Nat.pos_of_ne_zero _openMass))
  · exact progress first (Nat.pos_of_ne_zero _openMass)

theorem sound {mass start endAt : Nat} {c : FieldCursor} {rev es : Entries}
    (hit : loop mass start rev c = some (endAt,es,d)) :
    ∃ ps word, Counts mass ps word ∧ c.stream = word++d.stream ∧
      endAt = start+ps.length ∧ es = rev.reverse ++ entries start ps := by
  rw [loop] at hit;split at hit
  next done =>
    subst mass;cases hit
    exact ⟨[],[],.done,rfl,rfl,(List.append_nil _).symm⟩
  next openMass =>
    split at hit
    · contradiction
    next label r tag =>
      have shrinks := progress tag (Nat.pos_of_ne_zero openMass)
      obtain ⟨field,eq⟩ := found (Nat.zero_lt_succ _) tag
      split at hit
      next marker =>
        subst label
        split at hit
        · contradiction
        next z t more =>
          have usedTail := afterSkip more
          obtain ⟨b,skippedCount,skippedEq⟩ := skipped more
          obtain ⟨ps,xs,path,tail,len,live⟩ := sound hit
          exact ⟨_,_,.skip (Nat.pos_of_ne_zero openMass) field skippedCount path,
            by rw [eq,skippedEq,tail];simp only [List.append_assoc],
            by rw [List.length_append,List.length_replicate];omega,by rw [Compact.gaps];exact live⟩
      next active =>
        obtain ⟨ps,xs,path,tail,len,live⟩ := sound hit
        have pos := Nat.pos_of_ne_zero openMass
        have used := (frequency_bound _ _ pos field.1 active).1
        have nz : frequency label ≠ 0 := by intro no;rw [no] at used;contradiction
        exact ⟨_,_,.nonzero pos active field path,by rw [eq,tail,List.append_assoc],
          by rw [List.length_cons];omega,
          by rw [entries,ite_eq_right nz,live,List.reverse_cons,List.append_assoc];rfl⟩
termination_by c.stream.length
decreasing_by all_goals omega

end RCompress.Zstd.FSE.Fields
