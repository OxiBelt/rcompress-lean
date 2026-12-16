import RCompress.Formats.Zstd.Huffman.Pairs.StreamDispatch

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def payload (prior : Option Book) (h : Literals.Header) (xs : Bytes) :
    Option (Bytes × Option Book) := do
  match h.kind with
  | 0 => if xs.length = h.size then some (xs,prior) else none
  | 1 => match xs with
    | [x] => some (List.replicate h.size x,prior)
    | _ => none
  | 2 =>
    let (b,r) ← readBook xs
    let out ← compile b h r
    return (out,some b)
  | 3 =>
    let b ← prior
    let out ← compile b h xs
    return (out,prior)
  | _ => none

def parse (prior : Option Book) (k : Nat) (xs : Bytes) :
    Option (Bytes × Option Book × Bytes) := do
  let (h,content) ← Literals.readHeader xs
  if h.size ≤ k then
    let (data,tail) ← cut h.packed content
    let (out,next) ← payload prior h data
    return (out,next,tail)
  else none

theorem payload_eq (prior : Option Book) (h : Literals.Header) (xs : Bytes) :
    payload prior h xs = Literals.decode prior h xs := by
  simp only [payload,Literals.decode,compile_eq]
  rfl

theorem parse_eq (prior : Option Book) (k : Nat) (xs : Bytes) :
    parse prior k xs = Literals.read prior k xs := by
  simp only [parse,Literals.read,payload_eq]

theorem accepted {prior next : Option Book} {k : Nat} {xs out rest : Bytes} :
    parse prior k xs = some (out,next,rest) ↔
      out.length ≤ k ∧ ∃ head, Literals.Section prior out next head ∧ xs = head++rest := by
  rw [parse_eq,Literals.exact_read]

end RCompress.Zstd.Huffman.Pairs
