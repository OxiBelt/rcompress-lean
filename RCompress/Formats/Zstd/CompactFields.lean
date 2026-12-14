import RCompress.Formats.Zstd.Header

namespace RCompress.Zstd.Retarget

/-- Policy can enable any subset. A segment requires contiguous
    regeneration and an exact content size. -/
inductive Form where
  | unknown
  | counted
  | segment
  deriving DecidableEq, BEq, Repr

def Form.single : Form → Bool
  | .segment => true
  | _ => false

def Form.content (n : Nat) : Form → Option Nat
  | .unknown => none
  | _ => some n

def idTag (n : Nat) :=
  if n = 0 then 0 else if n < 256 then 1 else if n < 65536 then 2 else 3

def sizeTag (f : Form) (n : Nat) :=
  if f = .unknown ∨ (f = .segment ∧ n < 256) then 0
  else if 256 ≤ n ∧ n < 65792 then 1
  else if n < 2^32 then 2 else 3

def field (f : Form) (n : Nat) :=
  if f = .unknown then 0 else if 256 ≤ n ∧ n < 65792 then n-256 else n

def idWidth (tag : Nat) := (Descriptor.mk tag false false false 0).dictBytes
def sizeWidth (f : Form) (tag : Nat) := (Descriptor.mk 0 false false f.single tag).sizeBytes

def disclosure (f : Form) (tag raw : Nat) :=
  let w := sizeWidth f tag
  if w = 0 then none else some (if w = 2 then raw+256 else raw)

variable {n id tag raw : Nat} {f : Form}

theorem dictionary (limit : id < 2^32) :
    idTag id < 4 ∧ id < 2^(8*idWidth (idTag id)) := by
  unfold idTag
  repeat' split
  all_goals simp [idWidth,Descriptor.dictBytes] <;> omega

theorem id_minimum (valid : tag < 4) (fit : id < 2^(8*idWidth tag)) :
    id < 2^32 ∧ idWidth (idTag id) ≤ idWidth tag := by
  rcases tag with _ | _ | _ | _ | _ <;> try omega
  all_goals
    unfold idTag
    repeat' split
  all_goals simp [idWidth,Descriptor.dictBytes] at fit ⊢ <;> omega

theorem size_valid (cap : f = .unknown ∨ n < 2^64) :
    sizeTag f n < 4 ∧ field f n < 2^(8*sizeWidth f (sizeTag f n)) ∧
    disclosure f (sizeTag f n) (field f n) = f.content n := by
  cases f <;> simp [sizeTag,field,Form.content] at cap ⊢
  all_goals repeat' split
  all_goals simp [disclosure,sizeWidth,Form.single,Descriptor.sizeBytes] <;> omega

theorem size_minimum (valid : tag < 4) (fit : raw < 2^(8*sizeWidth f tag))
    (known : disclosure f tag raw = f.content n) :
    (f = .unknown ∨ n < 2^64) ∧ sizeWidth f (sizeTag f n) ≤ sizeWidth f tag := by
  rcases tag with _ | _ | _ | _ | _ <;> try omega
  all_goals
    cases f <;> simp [sizeTag] <;> repeat' split
  all_goals simp [disclosure,Form.content,sizeWidth,Form.single,Descriptor.sizeBytes]
    at fit known ⊢ <;> omega

end RCompress.Zstd.Retarget
