import RCompress.Core.Reservoir
import RCompress.Core.Tail

namespace RCompress.Wire

/-- A minimal-refill cursor. The proof fields erase on execution. -/
structure FieldCursor where
  word : Reservoir
  rest : Bytes
  valid : word.Valid
  short : word.size ≤ 7

namespace FieldCursor

def begin (xs : Bytes) : FieldCursor := ⟨⟨0,0⟩,xs,by unfold Reservoir.Valid;decide,by decide⟩
def stream (c : FieldCursor) := c.word.bits ++ unpack c.rest

def read (c : FieldCursor) (n : Nat) : Option (Nat × FieldCursor) :=
  match hit : c.word.request c.rest n with
  | none => none
  | some (x,r,xs) =>
    have compact := Reservoir.request_bounds c.valid c.short hit
    some (x,⟨r,xs,compact.1,compact.2.1⟩)

variable {x w : Nat} {c d : FieldCursor} {rest : Bits}

theorem trim (c : FieldCursor) : byteTail c.stream = c.rest :=
  byteTail_append (by simp [Reservoir.bits];have := c.short;omega) _

theorem read_eq (c : FieldCursor) (n : Nat) :
    (c.read n).map (fun (x,q) => (x,q.stream)) = readLow n c.stream := by
  have eq := Reservoir.request_exact c.word.bits c.rest n
  rw [c.valid.repr] at eq
  rw [read,stream,← eq]
  split <;> rename_i hit <;> exact (congrArg Reservoir.observe hit).symm

theorem form (hit : c.read w = some (x,d)) :
    x < 2^w ∧ c.stream = low w x ++ d.stream := by
  apply readLow_iff.mp
  rw [← read_eq,hit];rfl

theorem get (hit : readLow w c.stream = some (x,rest)) :
    ∃ d, c.read w = some (x,d) ∧ d.stream = rest := by
  rw [← read_eq] at hit
  obtain ⟨⟨v,d⟩,eq,endAt⟩ := Option.map_eq_some_iff.mp hit
  cases endAt
  exact ⟨d,eq,rfl⟩

theorem tail (hit : c.read w = some (x,d)) :
    d.rest = c.rest.drop (Reservoir.needed w c.word.size) := by
  rw [read] at hit;split at hit
  · contradiction
  next tag =>
    cases hit
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp tag
    cases eq;rfl

theorem tight (hit : c.read w = some (x,d)) :
    d.word.size + w + 8*d.rest.length = c.word.size + 8*c.rest.length ∧
      c.word.size + 8*Reservoir.needed w c.word.size ≤ w+7 := by
  have h := congrArg List.length (form hit).2
  simp only [stream,Reservoir.bits,List.length_append,low_length,unpack_length] at h
  have := Reservoir.refill_bound w c.word.size
  have := c.short
  omega

end FieldCursor
end RCompress.Wire
