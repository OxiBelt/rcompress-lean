import RCompress.Formats.Zstd.InspectFrame

namespace RCompress.Zstd.Inspect

def series (step : Step) (p : Policy) (k total : Nat) : List Frame → Option Nat
  | [] => some total
  | f :: fs =>
    match single step p k f with
    | none => none
    | some n => series step p (k-n) (total+n) fs

theorem series_eq (p : Policy) (k total : Nat) (fs : List Frame) :
    series one p k total fs =
      (concatenate (decodeFrame p) k fs).map (fun xs => total + xs.length) := by
  induction fs generalizing k total with
  | nil => rfl
  | cons f fs ih =>
    rw [series,single_eq,concatenate]
    cases decodeFrame p k f with
    | none => rfl
    | some xs =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,ih]
      cases concatenate (decodeFrame p) (k-xs.length) fs <;> simp [Nat.add_assoc]

def sizeWith (step : Step) (p : Policy) (k : Nat) (xs : Bytes) : Option Nat := do
  if xs = [] then none
  else
    let fs ← readSeries (xs.length/8) xs
    series step p k 0 fs

def size := sizeWith one

theorem size_eq (p : Policy) (k : Nat) (xs : Bytes) :
    size p k xs = (decode p k xs).map List.length := by
  unfold size sizeWith decode
  split
  next => rfl
  next =>
    cases readSeries (xs.length/8) xs with
    | none => rfl
    | some fs => simp [series_eq]

theorem size_iff {p : Policy} {k n : Nat} {xs : Bytes} :
    size p k xs = some n ↔ ∃ out, Stream p xs out ∧ out.length = n ∧ n ≤ k := by
  rw [size_eq,Option.map_eq_some_iff]
  simp only [decode_iff p _ _ _]
  grind

end RCompress.Zstd.Inspect
