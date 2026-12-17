import RCompress.Formats.Brotli.Segmentation.TileCardinalities

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def Stores (f : Bytes → Nat) (b : Nat) :=
  ∃ save : Bytes → Fin (2^b), ∃ fetch : Fin (2^b) → Nat,
    ∀ xs : Bytes, xs.length = 4 → fetch (save xs) = f xs

theorem needed {f : Bytes → Nat} {b : Nat} (ok : Canonical f) :
    Stores f b ↔ (values f).length ≤ 2^b := by
  constructor
  · rintro ⟨save,load,sound⟩
    have sub : values f ⊆ (List.finRange (2^b)).map load := by
      intro q h
      obtain ⟨xs,len,rfl⟩ := (attainable ok _).mp h
      exact List.mem_map.mpr ⟨_,List.mem_finRange _,sound xs len⟩
    have noDup : (values f).Nodup := unique _
    simpa using noDup.length_le_of_subset sub
  · intro le
    exact ⟨fun xs => Joint.index (values f) b (f xs),Joint.fetch (values f),fun xs h =>
      Joint.recoverIndex le ((attainable ok _).mpr ⟨xs,h,rfl⟩)⟩

theorem minimum {f : Bytes → Nat} (stable : Canonical f) {k d : Nat}
    (population : (values f).length = k) (a : 2^(d-1) < k) (b : k ≤ 2^d) (bits : Nat) :
    Stores f bits ↔ d ≤ bits := by
  rw [needed stable,population]
  constructor
  · intro h
    by_cases below : bits < d
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : bits ≤ d-1)
      omega
    omega
  · intro h
    exact Nat.le_trans b (Nat.pow_le_pow_right (by decide) h)

theorem exitBits (b : Nat) : Stores Joint.paired b ↔ 8 ≤ b :=
  minimum (fun _ h => exitEq h) census.1 (by decide) (by decide) b

theorem interiorBits (b : Nat) : Stores masks b ↔ 6 ≤ b :=
  minimum (fun _ h => interiorEq h) census.2.1 (by decide) (by decide) b

theorem allBits (b : Nat) : Stores fingerprint b ↔ 10 ≤ b :=
  minimum canonicalKey census.2.2 (by decide) (by decide) b

def Reports (b : Nat) :=
  ∃ save : Bytes → Fin (2^b), ∃ observe : Fin (2^b) → Rewrite → Nat → Nat × List Bool,
    ∀ xs : Bytes, xs.length = 4 → ∀ op, ∀ q < Segment.width op,
      observe (save xs) op q = (ending op q xs,flags op q xs)

def packMarks (r : Rewrite → Nat → List Bool) :=
  let part := fun op => encode 16 (fun q => row (r op q)) (Segment.width op)
  part .ferment+4096*part (.shift 0)

theorem answerBits (b : Nat) : Reports b ↔ 10 ≤ b := by
  rw [← allBits]
  constructor
  · rintro ⟨save,answer,ok⟩
    refine ⟨save,fun v =>
      Joint.recover (fun op q => (answer v op q).1)*2^28 +
        packMarks (fun op q => (answer v op q).2),?_⟩
    intro xs len
    have a := Joint.contract (xs := xs) (answer := fun op q => (answer (save xs) op q).1)
      (fun op q lo => by simp [ok xs len op q lo])
    have part (op : Rewrite) :
        encode 16 (fun q => row (answer (save xs) op q).2) (Segment.width op) = sector op xs :=
      same fun q lo => by simp [ok xs len op q lo]
    simp only [packMarks,a,part,fingerprint,masks]
  · rintro ⟨save,fetch,ok⟩
    refine ⟨save,fun i op q =>
      (Joint.observe (fetch i/2^28) op q,inside (fetch i%2^28) op q),?_⟩
    intro xs len op q hi
    have div : fingerprint xs / 2^28 = Joint.paired xs := by
      have := capacity xs
      unfold fingerprint;omega
    have mod : fingerprint xs % 2^28 = masks xs := by
      have := capacity xs
      unfold fingerprint;omega
    simp only [ok xs len,div,mod,Joint.read xs op hi,interior len op hi]

end Tile

end RCompress.Brotli.Segment
