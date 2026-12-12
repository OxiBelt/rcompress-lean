import RCompress.Formats.Zstd.LiteralHeader
import RCompress.Formats.Zstd.Huffman.FourEncode

namespace RCompress.Zstd.Literals
open Wire Huffman

def Streams (h : Header) (book : Book) (out packed : Bytes) :=
  if h.four then Four book.alphabet h.size out packed
  else Stream book.alphabet h.size out packed

def streams (h : Header) (book : Book) :=
  if h.four then readFour book.alphabet h.size else readStream book.alphabet h.size

theorem streams_iff {h : Header} {b : Book} {raw out : Bytes} :
    streams h b raw = some out ↔ Streams h b out raw := by
  unfold streams Streams
  split
  · exact four_exact
  · exact stream_exact

theorem Streams.length {h : Header} {b : Book} {raw out : Bytes} (s : Streams h b out raw) :
    out.length = h.size := by
  unfold Streams at s
  split at s
  · exact Four.length s
  · exact s.1

/-- Raw or RLE literals leave the existing Huffman book untouched.
    Only a newly transmitted tree replaces it. -/
inductive Data (prior : Option Book) (h : Header) : Bytes → Option Book → Bytes → Prop where
  | raw {xs : Bytes} : h.kind = 0 → xs.length = h.size → Data prior h xs prior xs
  | run {x} : h.kind = 1 → Data prior h (List.replicate h.size x) prior [x]
  | fresh {b out header bits} : h.kind = 2 → BookSpec b header → Streams h b out bits →
      Data prior h out (some b) (header ++ bits)
  | reuse {b out bits} : h.kind = 3 → prior = some b → Streams h b out bits →
      Data prior h out prior bits

def decode (prior : Option Book) (h : Header) (xs : Bytes) : Option (Bytes × Option Book) := do
  match h.kind with
  | 0 => if xs.length = h.size then some (xs,prior) else none
  | 1 => match xs with
    | [x] => some (List.replicate h.size x,prior)
    | _ => none
  | 2 =>
    let (book,r) ← readBook xs
    let out ← streams h book r
    return (out,some book)
  | 3 =>
    let book ← prior
    let out ← streams h book xs
    return (out,prior)
  | _ => none

variable {prior next : Option Book} {h : Header} {xs out tail : Bytes} {k : Nat}

theorem data_exact : decode prior h xs = some (out,next) ↔ Data prior h out next xs := by
  constructor
  · intro eq
    unfold decode at eq
    split at eq
    next zero =>
      split at eq
      next len => cases eq; exact .raw zero len
      next => contradiction
    next one =>
      split at eq
      · cases eq; exact .run one
      · contradiction
    next two =>
      obtain ⟨⟨b,r⟩,book,run⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_,spec,rfl⟩ := book_iff.mp book
      obtain ⟨_,bits,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .fresh two spec (streams_iff.mp bits)
    next three =>
      obtain ⟨b,book,run⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_,bits,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      exact .reuse three book (streams_iff.mp bits)
    next => contradiction
  · intro spec
    cases spec with
    | raw kind len => simp [decode,kind,len]
    | run kind => simp [decode,kind]
    | @fresh b out header bits kind book good =>
      have r := (book_iff (xs := header ++ bits) (tail := bits)).mpr ⟨_,book,rfl⟩
      simp [decode,kind,r,streams_iff.mpr good]
    | reuse kind book good => simp [decode,kind,book,streams_iff.mpr good]

theorem Data.length (spec : Data prior h out next xs) : out.length = h.size := by
  cases spec with
  | raw _ len => exact len
  | run => simp
  | fresh _ _ s | reuse _ _ s => exact s.length

inductive Section (prior : Option Book) : Bytes → Option Book → Bytes → Prop where
  | block {h : Header} {header data out : Bytes} {next : Option Book} : HeaderSpec h header → data.length = h.packed →
      Data prior h out next data → Section prior out next (header ++ data)

def read (prior : Option Book) (k : Nat) (xs : Bytes) : Option (Bytes × Option Book × Bytes) := do
  let (h,content) ← readHeader xs
  if h.size ≤ k then
    let (payload,tail) ← cut h.packed content
    let (out,next) ← decode prior h payload
    return (out,next,tail)
  else none

theorem exact_read :
    read prior k xs = some (out,next,tail) ↔
    out.length ≤ k ∧ ∃ sectionBytes, Section prior out next sectionBytes ∧ xs = sectionBytes ++ tail := by
  constructor
  · intro eq
    obtain ⟨⟨h,c⟩,hdr,more⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_,header,rfl⟩ := header_iff.mp hdr
    dsimp only at more
    split at more
    next enough =>
      obtain ⟨⟨_,_⟩,payload,body⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨size,rfl⟩ := cut_iff.mp payload
      obtain ⟨⟨_,_⟩,data,done⟩ := Option.bind_eq_some_iff.mp body
      cases done
      have spec := data_exact.mp data
      exact ⟨by rw [spec.length];exact enough,_,.block header size spec,(List.append_assoc ..).symm⟩
    next => contradiction
  · rintro ⟨enough,_,spec,rfl⟩
    cases spec with
    | @block h header data out next hdr size item =>
      have a := (header_iff (xs := header ++ (data ++ tail)) (tail := data ++ tail)).mpr
        ⟨_,hdr,rfl⟩
      have b := (cut_iff (bs := data ++ tail) (tail := tail)).mpr ⟨size,rfl⟩
      rw [item.length] at enough
      simp [read,a,b,enough,data_exact.mpr item]

end RCompress.Zstd.Literals
