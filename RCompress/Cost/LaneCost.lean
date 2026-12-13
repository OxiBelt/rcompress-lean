import RCompress.Formats.Zstd.LiteralEncode

namespace RCompress.Zstd.Literals.Lane
open Wire Huffman

def minBytes (four : Bool) (n : Nat) :=
  if four then 6 + 3*(chunk n/8+1) + ((n-3*chunk n)/8+1)
  else n/8+1

variable {a : Alphabet} {xs raw r : Bytes} {n : Nat} {b : Book} {h : Header}

theorem positive (ok : Stream a n xs raw) : n/8+1 ≤ raw.length := by
  obtain ⟨rfl,bs,spelled,rfl⟩ := ok
  rw [Reverse.finish_size]
  have enough : xs.length ≤ bs.length := by
    induction spelled with
    | nil => exact Nat.le_refl _
    | cons first _ ih =>
      obtain ⟨on,rfl⟩ := a.encoding.mp first
      rw [List.length_append,List.length_cons];have := a.progress on;omega
  omega

theorem parallel (ok : Four a n xs raw) : 6 ≤ n ∧ minBytes true n ≤ raw.length := by
  cases ok with
  | streams lo f g h one two three four =>
    refine ⟨lo,?_⟩
    have := positive one
    have := positive two
    have := positive three
    have := positive four
    simp only [minBytes,↓reduceIte,List.length_append,f.1,g.1,h.1]
    omega

theorem headerCost (ok : BookSpec b xs) : 2 ≤ xs.length := by
  obtain ⟨_,spec,_⟩ := ok
  cases spec with
  | direct lo tag packed =>
    rw [List.length_append,tag.1,packed];omega
  | compressed _ tag _ _ duo =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := duo
    rw [List.length_append,List.length_append,tag.1,Reverse.finish_size];omega

theorem bodyCost (ok : Streams h b xs raw) : minBytes h.four h.size ≤ raw.length := by
  unfold Streams at ok
  split at ok
  next yes => rw [yes];exact (parallel ok).2
  next no => rw [Bool.eq_false_iff.mpr no];exact positive ok

def minimum (h : Header) :=
  if h.kind = 2 then 2 + minBytes h.four h.size else
  if h.kind = 3 then minBytes h.four h.size else 0

theorem dataCost {prior next : Option Book} (ok : Data prior h xs next raw) :
    minimum h ≤ raw.length := by
  cases ok with
  | raw eq _ | run eq => simp [minimum,eq]
  | fresh eq book bits =>
    rw [minimum,ite_eq_left eq,List.length_append]
    exact Nat.add_le_add (headerCost book) (bodyCost bits)
  | reuse eq _ bits => simpa [minimum,eq] using bodyCost bits

theorem fourLimit {prior next : Option Book} (ok : Data prior h xs next raw)
    (four : h.four) (kind : 2 ≤ h.kind) : 10 ≤ raw.length := by
  have cost := dataCost ok
  cases ok <;> simp only [minimum,minBytes,four,↓reduceIte] at cost <;> split at cost <;>
    first | omega | (split at cost <;> omega)

theorem freshLimit {prior next : Option Book} (ok : Data prior h xs next raw)
    (four : h.four) (kind : h.kind = 2) : 12 ≤ raw.length := by
  have cost := dataCost ok
  simp only [minimum,minBytes,four,kind,↓reduceIte] at cost
  omega

theorem eid7297 {bs : Bits} (ok : BitsSpec h bs) (four : h.four) :
    6 ≤ h.size ∧ 6 ≤ h.packed := by
  cases ok with
  | coded _ _ _ _ _ lower =>
    rcases lower with rfl|yes
    · contradiction
    · exact yes
  | _ => contradiction

end RCompress.Zstd.Literals.Lane
