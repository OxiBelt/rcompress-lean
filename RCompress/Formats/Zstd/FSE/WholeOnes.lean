import RCompress.Formats.Zstd.FSE.ZeroFields

namespace RCompress.Zstd.FSE.Fields
open Wire

def burst (c : FieldCursor) : Option FieldCursor :=
  if c.word.data+1 = 2^c.word.size then
    match c.rest with
    | [] => none
    | x::xs =>
      if x = 255 then some {c with rest := xs} else none
  else none

variable {c d : FieldCursor} {amount x : Nat}

theorem repeated {r : Reservoir} (short : r.size ≤ 7) (full : r.data+1 = 2^r.size) :
    r.bits = List.replicate r.size true := by
  have all : ∀ n : Fin 8, low n.val (2^n.val-1) = List.replicate n.val true := by decide +kernel
  rw [Reservoir.bits,show r.data = 2^r.size-1 by omega]
  exact all ⟨r.size,Nat.lt_succ_of_le short⟩

theorem covers (hit : burst c = some d) :
    c.stream = List.replicate 8 true ++ d.stream ∧ c.rest = 255::d.rest := by
  rw [burst] at hit;split at hit
  next full =>
    split at hit
    · contradiction
    next a xs eq =>
      split at hit
      next on =>
        subst a;cases hit
        refine ⟨?_,eq⟩
        simp only [FieldCursor.stream,eq,unpack_cons,show octet 255 = List.replicate 8 true by rfl,
          repeated c.short full,← List.append_assoc,List.replicate_append_replicate,
          Nat.add_comm c.word.size 8]
      next => contradiction
  next => contradiction

theorem faster (hit : burst c = some d) : d.stream.length < c.stream.length := by
  rw [(covers hit).1,List.length_append,List.length_replicate];omega

theorem through (n : Nat) (eq : c.stream = List.replicate (2*n) true ++ d.stream)
    (amount : Nat) : scalar amount c = scalar (amount+3*n) d := by
  induction n generalizing amount c with
  | zero =>
    have same := unique (show c.stream = d.stream by simpa using eq)
    simp [same]
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),← List.replicate_append_replicate,
      List.append_assoc] at eq
    have read : readLow 2 c.stream = some (3,List.replicate (2*n) true ++ d.stream) :=
      readLow_iff.mpr ⟨by decide,eq⟩
    obtain ⟨r,part,rest⟩ := FieldCursor.get read
    rw [scalar,part,show amount+3*n.succ = amount+3+3*n by omega]
    exact ih rest (amount+3)

def skip (amount : Nat) (c : FieldCursor) : Option (Nat × FieldCursor) :=
  match more : burst c with
  | some d => skip (amount+12) d
  | none =>
    match pair : c.read 2 with
    | none => none
    | some (x,r) =>
      if x < 3 then some (amount+x,r)
      else skip (amount+3) r
termination_by c.stream.length
decreasing_by
  · exact faster more
  · exact less pair

theorem skip_eq (amount : Nat) (c : FieldCursor) : skip amount c = scalar amount c := by
  rw [skip];split
  next d hit => exact (skip_eq _ d).trans (through 4 (covers hit).1 amount).symm
  next =>
    rw [scalar]
    cases field : c.read 2 with
    | none => rfl
    | some pair =>
      obtain ⟨x,r⟩ := pair
      dsimp only
      split
      · rfl
      · exact skip_eq (amount+3) r
termination_by c.stream.length
decreasing_by
  · rename_i seen;exact faster seen
  · exact less field

end RCompress.Zstd.FSE.Fields
