import RCompress.Formats.Deflate.VariantGzip

namespace RCompress.Deflate.Variant
open Wire

inductive Many : Bytes → Bytes → Prop where
  | empty : Many [] []
  | join {a b x y} : gzip.Word (File .complete) a x → Many b y → Many (a++b) (x++y)

def members (k : Nat) : Nat → Bytes → Option Bytes
  | 0,xs => if xs = [] then some [] else none
  | n+1,xs => if xs = [] then some [] else do
    let (out,tail) ← gzip.check k xs
    let rest ← members (k-out.length) n tail
    return out++rest

def allMembers (k : Nat) (xs : Bytes) :=
  if xs = [] then none else members k (xs.length/20) xs

variable {k fuel : Nat} {out xs : Bytes}

theorem many_sound (got : members k fuel xs = some out) :
    out.length ≤ k ∧ Many out xs := by
  induction fuel generalizing k xs out with
  | zero =>
    rw [members] at got
    split at got
    · subst xs;cases got;exact ⟨Nat.zero_le _,.empty⟩
    · contradiction
  | succ n ih =>
    rw [members] at got
    split at got
    next => subst xs;cases got;exact ⟨Nat.zero_le _,.empty⟩
    next =>
      obtain ⟨⟨a,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨b,rest,eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨le,_,word,rfl⟩ := Shell.exact.mp head
      obtain ⟨smaller,tail⟩ := ih rest
      exact ⟨by rw [List.length_append];omega,.join word tail⟩

theorem many_complete (ok : Many out xs) (le : out.length ≤ k)
    (room : xs.length/20 ≤ fuel) : members k fuel xs = some out := by
  induction ok generalizing k fuel with
  | empty => cases fuel <;> simp [members]
  | @join a b x y head _ ih =>
    have low := min_size head
    rw [List.length_append] at room le
    cases fuel with
    | zero => omega
    | succ n =>
      have next := ih (k := k-a.length) (fuel := n) (by omega) (by omega)
      have hit : gzip.check k (x++y) = some (a,y) := Shell.exact.mpr ⟨by omega,_,head,rfl⟩
      have ne : x++y ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_append];omega)
      simp [members,ne,hit,next]

theorem all_iff :
    allMembers k xs = some out ↔ xs ≠ [] ∧ out.length ≤ k ∧ Many out xs := by
  rw [allMembers]
  split
  next e => simp [e]
  next ne =>
    exact ⟨fun h => ⟨ne,many_sound h⟩,fun h => many_complete h.2.2 h.2.1 (Nat.le_refl _)⟩

theorem extends_gzip (ok : Gzip.decode k xs = some out) : allMembers k xs = some out := by
  obtain ⟨le,ne,members⟩ := Gzip.decode_iff.mp ok
  refine all_iff.mpr ⟨ne,le,?_⟩
  clear ok le ne
  induction members with
  | nil => exact .empty
  | cons head _ ih => exact .join (Shell.included (gzip_base.mpr head)) ih

end RCompress.Deflate.Variant
