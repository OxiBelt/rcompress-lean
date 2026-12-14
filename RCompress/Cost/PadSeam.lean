import RCompress.Cost.PadCensus

namespace RCompress.Deflate.Splice.Pad
open Wire Align

variable {xs ys pad : List Piece} {bits hint : Bits} {n limit : Nat}

theorem beforeParts (p : Nat) (xs ys : List Piece) :
    before p (xs++ys) = before p xs ++ before (endAt p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append,before,before,cons,ih,List.append_assoc]

theorem aligned (ok : Fits (endAt 0 xs) limit hint pad) :
    endAt 0 (xs++pad) % 8 = 0 := by rw [append];exact ok.aligned

theorem kept (ok : Fits (endAt 0 xs) limit hint pad) :
    ∃ rest, unpack (commit (xs++pad)) = before 0 xs ++ hint ++ rest := by
  have le : (before 0 (xs++pad)).length%8 = 0 := by
    rw [byteCount];simpa [endAt] using aligned ok
  rw [committed,unpack_pack,align_already le,beforeParts]
  have eq := List.take_append_drop hint.length (before (endAt 0 xs) pad)
  rw [ok.agrees] at eq
  exact ⟨(before (endAt 0 xs) pad).drop hint.length,by rw [List.append_assoc,eq]⟩

theorem overhead (xs pad : List Piece) (ok : Fits (endAt 0 xs) limit hint pad)
    (pos : hint.length = padding (endAt 0 xs)) :
    8*(commit (xs++pad)).length + hint.length =
      8*price xs + (encode (endAt 0 xs) pad).length := by
  have end0 := aligned ok
  rw [append] at end0
  rw [committed,pack_length,byteCount,price,pack_length,follows]
  unfold endAt padding at *
  omega

theorem bounded {m : Method} (pos : hint.length = padding (endAt 0 xs))
    (chosen : pick (endAt 0 xs) limit hint = some m) :
    let withPad := commit (xs++code (endAt 0 xs) hint m)
    price xs ≤ withPad.length ∧ withPad.length ≤ price xs+11 := by
  have cost := overhead xs _ (valid pos chosen) pos
  rw [size] at cost
  have cap := room pos chosen
  have first := (valid pos chosen).agrees
  have le : hint.length ≤ charge (endAt 0 xs) m := by
    have h := congrArg List.length first
    rw [List.length_take,byteCount,size] at h
    omega
  by_cases e : (endAt 0 xs)%8 = 0
  · have empty : hint = [] := List.length_eq_zero_iff.mp (by rw [pos,padding,e])
    have eq : m = .plain := by
      have mem := List.minOn?_mem chosen
      change m ∈ candidates (endAt 0 xs) limit hint at mem
      simpa [options,e] using (List.mem_filter.mp mem).1
    rw [eq,charge] at cost
    have z : hint.length = 0 := by rw [empty];rfl
    rw [eq]
    intro wire;unfold wire;omega
  · unfold padding at pos
    intro wire;unfold wire;omega

end RCompress.Deflate.Splice.Pad
