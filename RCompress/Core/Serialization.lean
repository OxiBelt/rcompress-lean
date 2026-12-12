import RCompress.Core.ByteSeries

namespace RCompress.Wire.ByteGrammar

/-- Some fields have exactly one spelling per value. Varints need a
    separate relation since redundant groups can be legal. -/
def Canonical {α : Type} (g : ByteGrammar α) (valid : α → Prop) (put : α → Bytes) :=
  ∀ x xs, g.accepts x xs ↔ valid x ∧ xs = put x

variable {α : Type} {g : ByteGrammar α} {valid : α → Prop} {put : α → Bytes}
  {vs : List α} {xs : Bytes} {n : Nat}

theorem Canonical.seq (one : Canonical g valid put) :
    Sequence g vs xs ↔ (∀ v ∈ vs, valid v) ∧ xs = vs.flatMap put := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | cons first _ ih =>
      obtain ⟨ok,rfl⟩ := (one ..).mp first
      simpa [ok,ih.2] using ih.1
  · rintro ⟨ok,rfl⟩
    exact .serial (fun x hx => (one ..).mpr ⟨ok x hx,rfl⟩)

theorem Canonical.list (one : Canonical g valid put) :
    (many g n).accepts vs xs ↔ vs.length = n ∧ (∀ v ∈ vs, valid v) ∧ xs = vs.flatMap put := by
  rw [many_iff,one.seq]

def boundedList (valid : α → Prop) (maxCount : Nat) (vs : List α) :=
  vs.length ≤ maxCount ∧ ∀ v ∈ vs, valid v

def putList (put : α → Bytes) (vs : List α) := UInt8.ofNat vs.length :: vs.flatMap put

theorem Canonical.count (one : Canonical g valid put) (small : n < 256) :
    Canonical (counted g n) (boundedList valid n) (putList put) := by
  intro vs bs
  rw [counted_iff]
  simp only [one.seq,boundedList,putList]
  constructor
  · rintro ⟨le,_,_,⟨ok,rfl⟩,rfl⟩
    exact ⟨⟨le,ok⟩,rfl⟩
  · rintro ⟨⟨le,ok⟩,rfl⟩
    exact ⟨le,by omega,_,⟨ok,rfl⟩,rfl⟩

theorem le_canonical (w : Nat) : Canonical (le w) (fun x => x < 2^(8*w)) (little w) :=
  fun _ _ => leField_iff

theorem octet_canonical : Canonical byte (fun _ => True) (fun x => [x]) := by
  intro b xs
  simp [byte]

theorem nat_canonical : Canonical u8 (fun x => x < 256) (fun x => [UInt8.ofNat x]) :=
  fun _ _ => Iff.rfl

end RCompress.Wire.ByteGrammar
