import RCompress.Formats.Zstd.Literals.WidthPool
import RCompress.Formats.Zstd.InspectStream

namespace RCompress.Zstd.Inspect.Width

def one (s : Tracks) (p : Nat) (b : Block) : Option Count := do
  if b.kind = 2 then
    let (m,book,body) ← Literals.Validation.inspect s.tree 131072 b.payload
    let (qs,tables) ← Seq.readSection s.tables body
    let a ← Footprint.scan p s.repeats m qs
    if a.count ≤ 131072 then
      return ⟨(Need.fixed a.count).join a.need,a.count,⟨a.last,book,tables⟩⟩
    else none
  else if plain b ∧ b.size ≤ 131072 then
    return ⟨.fixed b.size,b.size,s⟩
  else none

theorem one_eq : one = Inspect.one := by
  funext s p b
  simp only [one,Inspect.one,Literals.Validation.inspect_eq,Option.bind_eq_bind,Option.bind_map,
    Function.comp_def]

def scan := scanWith one

theorem scan_eq : scan = Inspect.scan := by rw [scan,one_eq,Inspect.scan]

def size := sizeWith one

theorem size_eq (p : Policy) (k : Nat) (xs : Bytes) :
    size p k xs = (decode p k xs).map List.length := by
  rw [← Inspect.size_eq,size,one_eq,Inspect.size]

end RCompress.Zstd.Inspect.Width
