import RCompress.Formats.Gzip.HeaderQuotient

namespace RCompress.Gzip.Resume.Language
open Wire

/-- Zero pending strings and no checksum require at least one
    opaque byte to be a waiting state. -/
abbrev Closed := Fin 65535 ⊕ (Fin 65536 × BitVec 16)
abbrev Textual := Fin 65536 × Fin 2 × Stamp
abbrev AfterLength := Closed ⊕ Textual

/-- The first length byte is pending. Early checked states retain
    a flag choice and up to three unconstrained bytes. -/
abbrev Early := Fin 8 × Scanner.Shelf 4
abbrev BeforeLength := (Fin 7 × Fin 3) ⊕ ((Fin 3 × Fin 3 × CRC.Word) ⊕ Early)
abbrev PartialLength := UInt8 × Fin 3 × Stamp
abbrev Index := AfterLength ⊕ (BeforeLength ⊕ PartialLength)

/-- First three bytes or flags, last checksum byte, or a body index. -/
abbrev Code := (Fin 4 ⊕ UInt8) ⊕ Index

def stamp : Numbering Stamp := (Numbering.word 32).optional

def after : Numbering AfterLength :=
  let c := Numbering.numbers 65536 (by decide)
  let exactCount := (Numbering.numbers 65535 (by decide)).choice (c.pair (Numbering.word 16))
  exactCount.choice (c.pair ((Numbering.numbers 2 (by decide)).pair stamp))

def early : Numbering Early := (Numbering.numbers 8 (by decide)).pair (Scanner.numbered 3)

def prior : Numbering BeforeLength :=
  let modes := Numbering.numbers 3 (by decide)
  ((Numbering.numbers 7 (by decide)).pair modes).choice
    ((modes.pair (modes.pair (Numbering.word 32))).choice early)

def partialCount : Numbering PartialLength :=
  Numbering.byte.pair ((Numbering.numbers 3 (by decide)).pair stamp)

def index : Numbering Index := after.choice (prior.choice partialCount)
def codebook : Numbering Code :=
  ((Numbering.numbers 4 (by decide)).choice Numbering.byte).choice index

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

theorem capacities :
    early.count = 8*(1+256+256^2+256^3) ∧
    prior.count = 7*3+3*3*2^32+early.count ∧
    partialCount.count = 256*3*(1+2^32) ∧
    after.count = 65535+65536*65536+65536*2*(1+2^32) := by
  decide +kernel

theorem population : codebook.count = 566291572919328 := by decide +kernel

theorem room : 2^49 < codebook.count ∧ codebook.count+2 ≤ 2^50 := by
  rw [population];decide

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def earlyFlag (i : Fin 8) : UInt8 := UInt8.ofNat (6 + i.val%2 + 8*(i.val/2))

def flagIndex (f : UInt8) : Fin 8 := ⟨(2*(f.toNat/8)+f.toNat%2)%8,by omega⟩

def earlyWord (e : Early) := earlyFlag e.1 :: e.2.rev

def fromEarly (e : Early) : Body :=
  let f := earlyFlag e.1
  ⟨6-e.2.rev.length,stage f,some (CRC.run CRC.init (opening f ++ e.2.rev))⟩

def fromAfter : AfterLength → Body
  | .inl (.inl n) => ⟨n.val+1,.strings 0,none⟩
  | .inl (.inr (n,w)) => ⟨n,.strings 0,some (sampleState n w)⟩
  | .inr (n,m,c) => ⟨n,.strings (m.val+1),c⟩

def fromBefore : BeforeLength → Body
  | .inl (n,m) => ⟨n,.low m,none⟩
  | .inr (.inl (n,m,c)) => ⟨n,.low m,some c⟩
  | .inr (.inr e) => fromEarly e

def fromIndex : Index → Body
  | .inl a => fromAfter a
  | .inr (.inl b) => fromBefore b
  | .inr (.inr (l,m,c)) => ⟨0,.high m l,c⟩

def startState (k : Fin 4) : Wait :=
  if k.val = 0 then .first else if k.val = 1 then .second else
    if k.val = 2 then .method else .flags

def unpackCode : Code → Wait
  | .inl (.inl k) => startState k
  | .inl (.inr b) => .last b
  | .inr t => .data (fromIndex t)

def Body.Frame (q : Body) :=
  q.skip < 65536 ∧ q.stage.m ≤ 2 ∧
    match q.stage with
    | .strings _ => True
    | .high .. => q.skip = 0
    | .low _ => q.skip ≤ 6 ∧
      (q.crc.isSome = true → 3 ≤ q.skip → ∃ e, q = fromEarly e)

def Body.Waiting (q : Body) := ¬(q.boundary ∧ q.crc = none)

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

theorem flag_bits (k : Fin 8) :
    (earlyFlag k).toNat < 32 ∧ (earlyFlag k).toNat.testBit 1 = true ∧
    (earlyFlag k).toNat.testBit 2 = true ∧ flagIndex (earlyFlag k) = k := by
  revert k
  decide +kernel

theorem flags_all {f : UInt8} (ok : f.toNat < 32) (check : f.toNat.testBit 1 = true)
    (extra : f.toNat.testBit 2 = true) : earlyFlag (flagIndex f) = f := by
  revert f
  decide +kernel

theorem early_phase (e : Early) :
    (fromEarly e).stage =
      .low (number ((earlyFlag e.1).toNat.testBit 3) ((earlyFlag e.1).toNat.testBit 4)) := by
  simp [fromEarly,stage,entry,(flag_bits e.1).2.2.1]

theorem early_range (e : Early) : (fromEarly e).Frame ∧ (fromEarly e).Waiting := by
  have count := count_raw (earlyFlag e.1) (List.mem_map.mpr
    ⟨_,List.mem_range.mpr (flag_bits e.1).1,UInt8.ofNat_toNat ..⟩)
  have small : (fromEarly e).skip ≤ 6 := Nat.sub_le ..
  refine ⟨⟨by omega,Nat.le_of_lt_succ count,?_⟩,?_⟩
  · rw [early_phase]
    exact ⟨small,fun _ _ => ⟨e,rfl⟩⟩
  · simp [Body.Waiting,fromEarly]

theorem index_range (x : Index) : (fromIndex x).Frame ∧ (fromIndex x).Waiting := by
  rcases x with ((n|⟨n,w⟩)|⟨n,m,c⟩)|((⟨n,m⟩|⟨n,m,c⟩|e)|⟨l,m,c⟩)
  all_goals first | exact early_range _ | skip
  all_goals simp [Body.Frame,Body.Waiting,Body.boundary,fromIndex,fromBefore,fromAfter,Phase.m] <;>
    omega

theorem as_wait (x : Index) : endOf (fromIndex x) = .need (unpackCode (.inr x)) := by
  rw [endOf,ite_eq_right (index_range x).2];rfl

end RCompress.Gzip.Resume.Language

namespace RCompress.Gzip.Resume.Language

def classId : Code → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr (.inl (.inl (.inl _))) => 2
  | .inr (.inl (.inl (.inr _))) => 3
  | .inr (.inl (.inr _)) => 4
  | .inr (.inr (.inl (.inl _))) => 5
  | .inr (.inr (.inl (.inr (.inl _)))) => 6
  | .inr (.inr (.inl (.inr (.inr _)))) => 7
  | .inr (.inr (.inr _)) => 8

def sizesByClass :=
  [4,256,65535,65536*65536,65536*2*(1+2^32),7*3,3*3*2^32,early.count,partialCount.count]

theorem account : sizesByClass.sum = codebook.count := by decide +kernel

end RCompress.Gzip.Resume.Language
