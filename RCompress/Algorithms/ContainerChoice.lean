import RCompress.Formats.Container.Roundtrip

namespace RCompress.Container.Store
open Wire Brotli.Uniform SelfSize

def wrapLength (size : Nat) := 5 + width size + size

theorem wrap_size (p : Profile) (codec : Codec) (payload : Bytes) :
    (wrap p codec payload).length = wrapLength (plain codec payload).put.length := by
  rw [wrap,Frame.put,List.length_append,List.length_cons,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Chunk.put,blobBytes,List.length_append]
  simp only [wrapLength,width,Frame.signature,List.length_cons,List.length_nil]
  omega

theorem monotone {x y : Nat} (smaller : x < y) : wrapLength x < wrapLength y := by
  have := mono (Nat.le_of_lt smaller)
  unfold wrapLength
  omega

theorem charge (n : Nat) (payload : Bytes) :
    (plain (.br n) payload).put.length = 3 + width n + payload.length := by
  simp only [plain,Piece.item,Piece.put,header,Header.put,Codec.put,List.length_append,
    List.length_cons,width]
  rw [show (Kind.data .whole ⟨false,none⟩).extra.length = 1 from rfl]
  omega

def encode (p : Profile) (xs : Bytes) :=
  match xs with
  | [] => compact p []
  | b::bs =>
    let n := bs.length+1
    if n ≤ 16777216 ∧ bs.all (· == b) then
      let payload := Tile.shortest b n
      if width n + payload.length < n then wrap p (.br n) payload
      else compact p xs
    else compact p xs

theorem encode_roundtrip (p : Policy) (s : Brotli.Standard) {xs : Bytes} {limit : Nat}
    (fits : xs.length + 3 < 2^63) (cap : xs.length ≤ limit) :
    extract p s limit (encode p.profile xs) = some (archive xs) := by
  have raw := compact_roundtrip p s fits cap
  cases xs with
  | nil => exact raw
  | cons b bs =>
    simp only [encode]
    split
    next flat =>
      split
      next worth =>
        have shape : b::bs = List.replicate (bs.length+1) b := by
          rw [List.replicate_succ]
          exact congrArg (b :: ·) (List.eq_replicate_iff.mpr
            ⟨rfl,fun x hx => eq_of_beq (List.all_eq_true.mp flat.2 _ hx)⟩)
        have spec := Tile.shortest_candidate s.context (Brotli.ordinary s)
          b (bs.length+1) (by omega) flat.1
        rw [← shape] at spec
        rw [List.length_cons] at fits
        have fit : (plain (.br (b::bs).length) (Tile.shortest b (bs.length+1))).put.length < 2^63 := by
          rw [charge,List.length_cons]
          omega
        have result := br_roundtrip (xs := b::bs) (wire := Tile.shortest b (bs.length+1))
          p s spec fit (by rw [List.length_cons];omega) cap
        rw [List.length_cons] at result
        exact result
      next => exact raw
    next => exact raw

theorem encode_le (p : Profile) (xs : Bytes) :
    (encode p xs).length ≤ (compact p xs).length := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons b bs =>
    simp only [encode]
    split
    · split
      next worth =>
        change (wrap _ _ _).length ≤ (wrap p .raw (b::bs)).length
        have raw : (plain .raw (b::bs)).put.length = 3+(bs.length+1) := size _
        rw [wrap_size,wrap_size,charge,raw]
        exact Nat.le_of_lt (monotone (by omega))
      next => exact Nat.le_refl _
    · exact Nat.le_refl _

theorem uniform_size (p : Profile) (b : UInt8) {n : Nat} (pos : 0 < n) (hi : n ≤ 16777216) :
    (encode p (List.replicate n b)).length =
    min (wrapLength (3+n)) (wrapLength (3+width n+(Tile.shortest b n).length)) := by
  obtain _|m := n
  · contradiction
  rw [List.replicate_succ,encode]
  have all : (List.replicate m b).all (· == b) = true := by
    rw [List.all_eq_true]
    intro x mem
    simp [List.eq_of_mem_replicate mem]
  simp only [List.length_replicate,all,hi,and_self,↓reduceIte]
  split
  next worth =>
    rw [wrap_size,charge,Nat.min_eq_right (Nat.le_of_lt (monotone (by omega)))]
  next costly =>
    have bound : 3+(m+1) ≤ 3+width (m+1)+(Tile.shortest b (m+1)).length := by omega
    have cost := mono bound
    rw [compact_size,List.length_cons,List.length_replicate,wrapLength,wrapLength]
    rw [Nat.add_comm (m+1) 3]
    omega

end RCompress.Container.Store
