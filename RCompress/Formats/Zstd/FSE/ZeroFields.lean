import RCompress.Formats.Zstd.FSE.PackedBound

namespace RCompress.Zstd.FSE.Fields
open Wire

variable {c d : FieldCursor} {n i amount : Nat} {bs rest : Bits}

theorem unique (same : c.stream = d.stream) : c = d := by
  have eq : c.rest = d.rest := c.trim.symm.trans ((congrArg byteTail same).trans d.trim)
  unfold FieldCursor.stream at same
  rw [eq] at same
  have data := List.append_cancel_right same
  have word := (c.valid.repr.symm.trans (congrArg Reservoir.ofBits data)).trans d.valid.repr
  cases c;cases d;congr

theorem less (hit : c.read 2 = some (n,d)) : d.stream.length < c.stream.length := by
  rw [(FieldCursor.form hit).2,List.length_append,low_length];omega

def scalar (extra : Nat) (c : FieldCursor) : Option (Nat × FieldCursor) :=
  match hit : c.read 2 with
  | none => none
  | some (x,r) =>
    if x < 3 then some (extra+x,r)
    else scalar (extra+3) r
termination_by c.stream.length
decreasing_by exact less hit

theorem scalar_sound {c : FieldCursor} {amount : Nat} (hit : scalar amount c = some (n,d)) :
    ∃ k word, ZeroRun k word ∧ c.stream = word++d.stream ∧ n = amount+k := by
  rw [scalar] at hit;split at hit
  · contradiction
  next x r field =>
    obtain ⟨range,eq⟩ := FieldCursor.form field
    split at hit
    next low =>
      cases hit
      exact ⟨_,_,.last low (field_iff.mpr ⟨range,rfl⟩),eq,rfl⟩
    next high =>
      obtain ⟨k,bits,path,split,add⟩ := scalar_sound hit
      have max : x = 3 := by omega
      subst x
      exact ⟨_,_,.next (field_iff.mpr ⟨range,rfl⟩) path,by rw [eq,split,List.append_assoc],by omega⟩
termination_by c.stream.length
decreasing_by rename_i seen _;exact less seen

theorem scalar_read (valid : ZeroRun n bs) (eq : c.stream = bs++rest) (amount : Nat) :
    ∃ d, scalar amount c = some (amount+n,d) ∧ d.stream = rest := by
  induction valid generalizing amount c with
  | last lt field =>
    obtain ⟨x,got,endAt⟩ := FieldCursor.get ((readLow_exact ..).mpr ⟨_,field,eq⟩)
    refine ⟨_,?_,endAt⟩
    rw [scalar,got];exact ite_eq_left lt
  | next field _ ih =>
    rw [List.append_assoc] at eq
    obtain ⟨x,got,endAt⟩ := FieldCursor.get ((readLow_exact ..).mpr ⟨_,field,eq⟩)
    obtain ⟨_,done,tail⟩ := ih endAt (amount+3)
    refine ⟨_,?_,tail⟩
    rw [scalar,got,← Nat.add_assoc];exact done

end RCompress.Zstd.FSE.Fields
