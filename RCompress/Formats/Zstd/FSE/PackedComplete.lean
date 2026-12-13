import RCompress.Formats.Zstd.FSE.PackedCounts

namespace RCompress.Zstd.FSE.Fields
open Wire
open Compact (Entries entries)

variable {c d : FieldCursor} {m n : Nat} {ps : Distribution} {word rest : Bits}

theorem complete (ok : Counts m ps word) (eq : c.stream = word++rest)
    (start : Nat) (rev : Entries) :
    ∃ d, loop m start rev c = some (start+ps.length,rev.reverse ++ entries start ps,d) ∧
      d.stream = rest := by
  induction ok generalizing c start rev with
  | done => exact ⟨c,by rw [loop,entries,List.append_nil];rfl,eq⟩
  | @nonzero n x a b ps pos active head _ ih =>
    rw [List.append_assoc] at eq
    obtain ⟨r,read,eq⟩ := got (Nat.zero_lt_succ _) head eq
    obtain ⟨d,scan,last⟩ := ih eq (start+1) ((start,frequency x)::rev)
    have used := (frequency_bound _ _ pos head.1 active).1
    have nz : frequency x ≠ 0 := by intro no;rw [no] at used;contradiction
    refine ⟨d,?_,last⟩
    rw [loop,dite_eq_right (Nat.ne_of_gt pos),read,List.length_cons,entries,ite_eq_right nz]
    rw [List.reverse_cons,List.append_assoc,show start+1+ps.length = start+(ps.length+1) by omega] at scan
    dsimp only
    rw [ite_eq_right active];exact scan
  | @skip n z a b bits ps pos tag zeros _ ih =>
    rw [List.append_assoc,List.append_assoc] at eq
    obtain ⟨r,read,eq⟩ := got (Nat.zero_lt_succ _) tag eq
    obtain ⟨t,skipped,eq⟩ := canSkip zeros eq
    obtain ⟨d,scan,last⟩ := ih eq (start+(z+1)) rev
    refine ⟨d,?_,last⟩
    rw [loop,dite_eq_right (Nat.ne_of_gt pos),read,List.length_append,List.length_replicate,
      Compact.gaps,← Nat.add_assoc]
    dsimp only
    rw [ite_eq_left rfl,skipped];exact scan

end RCompress.Zstd.FSE.Fields
