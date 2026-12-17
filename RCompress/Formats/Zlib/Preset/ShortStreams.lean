import RCompress.Formats.Zlib.Preset.BoundedCopy

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Input cap is the number of consumed raw bytes including final padding.
    Output cap is independent of the advertised history window. -/
def need (w b k : Nat) := if k < 3 then 0 else reach w b

def Within (rule : Deflate.Dynamic.Rule) (w b k : Nat) (h g : Bytes) :=
  ∀ raw out, raw.length ≤ b → out.length ≤ k →
    (Deflate.Stream rule w h out raw ↔ Deflate.Stream rule w g out raw)

variable {w pos b k : Nat} {h g out xs : Bytes} {rule : Deflate.Dynamic.Rule} {bs : Wire.Bits}

theorem shortBits (ok : Deflate.StreamBits rule w pos h out bs) (len : bs.length ≤ 8*b)
    (same : retain (reach w b) h = retain (reach w b) g) :
    Deflate.StreamBits rule w pos g out bs := by
  induction ok generalizing g with
  | last step => exact .last (block step len same)
  | cons step _ ih =>
    rw [List.length_append] at len
    exact .cons (block step (by omega) same) (ih (by omega) (extend same _))

theorem tiny {ts : List Token} (ok : Expands (Deflate.Fused.policy w) h ts out)
    (size : out.length < 3) : Expands (Deflate.Fused.policy w) g ts out := by
  induction ok generalizing g with
  | nil => exact .nil _
  | @cons h t ts a b head _ ih =>
    rw [List.length_append] at size
    cases t with
    | lit => exact .cons head (ih (by omega))
    | copy d n =>
      have lo : 3 ≤ n := head.1.2.2.1
      have eq := head.2.1
      omega

theorem transport (ok : Deflate.Stream rule w h out xs)
    (size : xs.length ≤ b) (room : out.length ≤ k)
    (same : retain (need w b k) h = retain (need w b k) g) :
    Deflate.Stream rule w g out xs := by
  rw [need] at same
  split at same
  · obtain ⟨_,spell,run⟩ := Deflate.Context.split.mp ok
    exact spell.output.mpr (tiny run (by omega))
  · obtain ⟨data,pad,run,short,eq⟩ := ok
    have len := congrArg List.length eq
    rw [unpack_length,List.length_append] at len
    exact ⟨data,pad,shortBits run (by omega) same,short,eq⟩

theorem sufficientCaps (same : retain (need w b k) h = retain (need w b k) g)
    (rule : Deflate.Dynamic.Rule) : Within rule w b k h g :=
  fun _ _ len room => ⟨fun ok => transport ok len room same,fun ok => transport ok len room same.symm⟩

theorem preserveRead (rule : Deflate.Dynamic.Rule) (size : xs.length ≤ b)
    (same : retain (need w b k) h = retain (need w b k) g) :
    Deflate.readStream rule w h k xs = Deflate.readStream rule w g k xs := by
  apply Option.ext
  rintro ⟨out,tail⟩
  rw [Deflate.stream_iff,Deflate.stream_iff]
  constructor
  · rintro ⟨le,raw,ok,rfl⟩
    rw [List.length_append] at size
    exact ⟨le,raw,transport ok (by omega) le same,rfl⟩
  · rintro ⟨le,raw,ok,rfl⟩
    rw [List.length_append] at size
    exact ⟨le,raw,transport ok (by omega) le same.symm,rfl⟩

theorem unused (rule : Deflate.Dynamic.Rule) (short : k < 3) (w : Nat) (h g xs : Bytes) :
    Deflate.readStream rule w h k xs = Deflate.readStream rule w g k xs := by
  apply preserveRead rule (Nat.le_refl _)
  rw [need,ite_eq_left short]
  exact (visible ..).mpr fun _ lt => by omega

end RCompress.Zlib.Preset
