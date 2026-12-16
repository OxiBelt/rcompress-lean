import RCompress.Formats.Zstd.Templates.ByteGate

namespace RCompress.Zstd.Templates
open Wire Huffman

/-- Reuse the baseline sequence reader and window policy. Only the
    literal-section transfer changes. -/
def block (c : Context) (old : Tracks) (history : Bytes) (k : Nat) (b : Block) :
    Option (Bytes × Tracks) := do
  let cap := min k (blockLimit c.window)
  if b.kind = 2 then
    let (pool,tree,rest) ← Pairs.parse old.tree cap b.payload
    let (qs,tables) ← Seq.readSection old.tables rest
    let (out,r) ← executeIndexed c old.repeats history pool cap qs
    return (out,⟨r,tree,tables⟩)
  else
    let out ← plainBlock cap b
    return (out,old)

theorem block_eq (c : Context) (s : Tracks) (h : Bytes) (k : Nat) (b : Block) :
    block c s h k b = part c s h k b := by
  simp only [block,part,Pairs.parse_eq]

theorem block_spec {c : Context} {s u : Tracks} {h xs : Bytes} {k : Nat} {b : Block} :
    block c s h k b = some (xs,u) ↔ Part c s h b xs u ∧ xs.length ≤ k := by
  rw [block_eq,part_iff]

def loop (c : Context) (s : Tracks) (h : Bytes) (k : Nat) :
    List Block → Option (Bytes × Tracks)
  | [] => some ([],s)
  | b::bs => do
    let (x,t) ← block c s h k b
    let (y,u) ← loop c t (LZ.retain (c.window+1) (h++x)) (k-x.length) bs
    return (x++y,u)

theorem loop_eq : loop = boundedBlocks := by
  funext c s h k bs
  induction bs generalizing s h k with
  | nil => rfl
  | cons b rest ih => simp only [loop,boundedBlocks,block_eq,ih]

end RCompress.Zstd.Templates
