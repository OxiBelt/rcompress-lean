import RCompress.Formats.Zstd.Huffman.WidthStream
import RCompress.Formats.Zstd.Literals

namespace RCompress.Zstd.Huffman.Validation
open Wire

def four (f : Engine) (n : Nat) (xs : Bytes) : Option Unit := do
  if n < 6 then none else
    let (n1,r) ← readLittle 2 xs
    let (n2,r) ← readLittle 2 r
    let (n3,r) ← readLittle 2 r
    let (a,r) ← cut n1 r
    let (b,r) ← cut n2 r
    let (c,d) ← cut n3 r
    stream f (chunk n) a
    stream f (chunk n) b
    stream f (chunk n) c
    stream f (n-3*chunk n) d
    return ()

theorem four_eq (b : Book) (n : Nat) (xs : Bytes) :
    four (compile b) n xs = (readFour b.alphabet n xs).map (fun _ => ()) := by
  rw [four,readFour]
  split
  next => rfl
  next =>
    simp only [stream_eq,Option.bind_eq_bind,Option.bind_map,Option.map_bind,
      Function.comp_def,Option.pure_def,Option.map_some]

def check (h : Literals.Header) (book : Book) (xs : Bytes) : Option Unit :=
  let engine := compile book
  if h.four then four engine h.size xs else stream engine h.size xs

theorem check_eq (h : Literals.Header) (book : Book) (xs : Bytes) :
    check h book xs = (Literals.streams h book xs).map (fun _ => ()) := by
  simp only [check,Literals.streams]
  split
  · exact four_eq ..
  · exact stream_eq ..

end RCompress.Zstd.Huffman.Validation
