import RCompress.Formats.Zstd.Huffman.WidthFour

namespace RCompress.Zstd.Literals.Validation
open Wire Huffman

def data (prior : Option Book) (h : Header) (xs : Bytes) : Option (Option Book) := do
  match h.kind with
  | 0 => if xs.length = h.size then some prior else none
  | 1 => match xs with
    | [_] => some prior
    | _ => none
  | 2 =>
    let (book,body) ← readBook xs
    Huffman.Validation.check h book body
    return some book
  | 3 =>
    let book ← prior
    Huffman.Validation.check h book xs
    return prior
  | _ => none

theorem data_eq (prior : Option Book) (h : Header) (xs : Bytes) :
    data prior h xs = (decode prior h xs).map Prod.snd := by
  unfold data decode
  generalize h.kind = n
  rcases n with _|_|_|_|n
  · simp only; split <;> rfl
  · rcases xs with _|⟨_,_|_⟩ <;> rfl
  · simp only [Huffman.Validation.check_eq,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
      Function.comp_def,Option.pure_def,Option.map_some]
  · simp only [Huffman.Validation.check_eq,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
      Function.comp_def,Option.pure_def,Option.map_some]
  · rfl

def inspect (prior : Option Book) (k : Nat) (xs : Bytes) :
    Option (Nat × Option Book × Bytes) := do
  let (h,content) ← readHeader xs
  if h.size ≤ k then
    let (payload,tail) ← cut h.packed content
    let next ← data prior h payload
    return (h.size,next,tail)
  else none

theorem inspect_eq (prior : Option Book) (k : Nat) (xs : Bytes) :
    inspect prior k xs =
      (read prior k xs).map (fun result => (result.1.length,result.2)) := by
  rw [inspect,read]
  cases readHeader xs with
  | none => rfl
  | some pair =>
    obtain ⟨h,rest⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    next =>
      cases cut h.packed rest with
      | none => rfl
      | some pair =>
        obtain ⟨payload,tail⟩ := pair
        simp only [Option.bind_some,data_eq]
        cases e : decode prior h payload with
        | none => rfl
        | some pair =>
          obtain ⟨pool,book⟩ := pair
          simp [(data_exact.mp e).length]
    next => rfl

end RCompress.Zstd.Literals.Validation
