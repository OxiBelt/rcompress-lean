import RCompress.Core.Numbering
import RCompress.Core.FixedScan

namespace RCompress.Wire.Scanner
open Numbering

def makeShelf {n : Nat} : Option (UInt8 × Shelf n) → Shelf (n+1)
  | none => ⟨[],by simp⟩
  | some (x,s) => ⟨x::s.rev,by rw [List.length_cons];exact Nat.succ_lt_succ s.short⟩

def splitShelf {n : Nat} : Shelf (n+1) → Option (UInt8 × Shelf n)
  | ⟨[],_⟩ => none
  | ⟨x::xs,h⟩ => some (x,⟨xs,Nat.lt_of_succ_lt_succ h⟩)

def numbered : (n : Nat) → Numbering (Shelf (n+1))
  | 0 =>
    {count := 1,positive := by decide,rank := fun _ => 0,unrank := fun _ => ⟨[],by decide⟩,
     bound := fun _ => by decide
     decode := by
       rintro ⟨xs,h⟩
       have : xs = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
       subst xs;rfl
     encode := fun _ _ => by omega}
  | n+1 =>
    (byte.pair (numbered n)).optional.transform makeShelf splitShelf
      (by rintro ⟨xs,_⟩;cases xs <;> rfl)
      (by rintro (_|⟨_,_⟩) <;> rfl)

variable {σ α : Type}

def freeze (code : Numbering σ) : Gate σ α → Gate Nat α
  | .need s => .need (code.rank s)
  | .accept x => .accept x
  | .reject => .reject

def thaw (code : Numbering σ) : Gate Nat α → Gate σ α
  | .need i => if i < code.count then .need (code.unrank i) else .reject
  | .accept x => .accept x
  | .reject => .reject

theorem thaw_freeze (code : Numbering σ) (s : Gate σ α) :
    thaw code (freeze code s) = s := by cases s <;> simp [freeze,thaw,code.bound,code.decode]

def packed (p : Scanner σ α) (code : Numbering σ) (s : Gate Nat α) (xs : Bytes) :=
  let (next,tail) := p.feed (thaw code s) xs
  (freeze code next,tail)

theorem packed_eq (p : Scanner σ α) (code : Numbering σ) (s : Gate σ α) (xs : Bytes) :
    p.packed code (freeze code s) xs =
      (freeze code (p.feed s xs).1,(p.feed s xs).2) := by rw [packed,thaw_freeze]

theorem packed_add (p : Scanner σ α) (code : Numbering σ) (s : Gate Nat α) (xs ys : Bytes) :
    p.packed code s (xs++ys) =
      let (q,r) := p.packed code s xs
      p.packed code q (r++ys) := by
  rw [packed,resume]
  simp only [packed,thaw_freeze]

end RCompress.Wire.Scanner
