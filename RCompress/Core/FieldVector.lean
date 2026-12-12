import RCompress.Core.Fields

namespace RCompress.Wire

inductive Fields (w : Nat) : List Nat → Bits → Prop where
  | nil : Fields w [] []
  | cons {x a xs b} : Field w x a → Fields w xs b → Fields w (x :: xs) (a ++ b)

def putFields (w : Nat) (xs : List Nat) := xs.flatMap (low w)

def readFields (w : Nat) : Nat → Reader (List Nat)
  | 0, bits => some ([],bits)
  | n+1, bits => do
    let (x,r) ← readLow w bits
    let (xs,tail) ← readFields w n r
    return (x::xs,tail)

variable {w n : Nat} {xs : List Nat} {bs rest : Bits}

theorem fields_shape : Fields w xs bs ↔ (∀ x ∈ xs, x < 2^w) ∧ bs = putFields w xs := by
  constructor
  · intro e
    induction e with
    | nil => exact ⟨by simp,rfl⟩
    | cons head _ ih =>
      obtain ⟨ok,rfl⟩ := field_iff.mp head
      obtain ⟨tail,rfl⟩ := ih
      exact ⟨by simpa only [List.forall_mem_cons] using And.intro ok tail,rfl⟩
  · rintro ⟨all,rfl⟩
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      exact .cons (field_iff.mpr ⟨all x (by simp),rfl⟩)
        (ih fun y hy => all y (List.mem_cons_of_mem _ hy))

theorem readFields_iff :
    readFields w n bs = some (xs,rest) ↔
    xs.length = n ∧ (∀ x ∈ xs, x < 2^w) ∧ bs = putFields w xs ++ rest := by
  induction n generalizing xs bs with
  | zero => cases xs <;> simp [readFields,putFields,eq_comm]
  | succ n ih =>
    constructor
    · intro got
      rw [readFields] at got
      obtain ⟨⟨x,r⟩,one,more⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨⟨ys,t⟩,later,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨ok,rfl⟩ := readLow_iff.mp one
      obtain ⟨len,all,rfl⟩ := ih.mp later
      exact ⟨by simpa,by simpa only [List.forall_mem_cons] using And.intro ok all,
        (List.append_assoc ..).symm⟩
    · rintro ⟨len,all,rfl⟩
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have first := all x (by simp)
        have tail := (ih (xs := xs) (bs := putFields w xs ++ rest)).mpr
          ⟨Nat.succ.inj len,fun y hy => all y (List.mem_cons_of_mem _ hy),rfl⟩
        rw [readFields,show putFields w (x :: xs) = low w x ++ putFields w xs by rfl,
          List.append_assoc, readLow_emit first]
        simp [tail]

theorem putFields_len (w : Nat) (xs : List Nat) :
    (putFields w xs).length = xs.length * w := by
  induction xs with
  | nil => simp [putFields]
  | cons x xs ih =>
    unfold putFields at *
    rw [List.flatMap_cons,List.length_append,low_length,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

end RCompress.Wire
