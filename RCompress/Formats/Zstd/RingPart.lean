import RCompress.Algorithms.SplitReplay
import RCompress.Core.GrowingRing
import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.SplitReplay
open LZ

def source (p : Policy) (h : Header) (d : Dictionary) : Sources :=
  ⟨h.window,d.content.toArray,p.rule⟩

theorem context_eq (p : Policy) (h : Header) (d : Dictionary) :
    (source p h d).ctx = context p h d := by simp [source,Sources.ctx,context]

/-- Hold the extra byte only when the initial context can address it.
    A fixed ceiling avoids resizing merely to release one byte later. -/
def Sources.ceiling (src : Sources) :=
  match src.rule with
  | .rfc => if src.dict.isEmpty then src.window-1 else src.window
  | .inclusive => src.window

theorem ceiling_eq (src : Sources) : src.ceiling = src.ctx.reach 0 := by
  unfold Sources.ceiling Sources.ctx Context.reach
  cases src.rule <;> simp [Array.toList_eq_nil_iff]

def buffered (src : Sources) (old : Tracks) (ring : Ring) (written k : Nat)
    (b : Block) : Option (Buffer × Tracks) := do
  let cap := min k (blockLimit src.window)
  if b.kind = 2 then
    let (pool,tree,rest) ← Literals.read old.tree cap b.payload
    let (seqs,tables) ← Seq.readSection old.tables rest
    let (out,r) ← loop src old.repeats ⟨ring,#[]⟩ written pool cap seqs
    return (out.out,⟨r,tree,tables⟩)
  else
    let out ← plainBlock cap b
    return (out.toArray,old)

variable {src : Sources} {ring : Ring} {h : Bytes}

theorem enough (ok : ring.Growing src.ceiling h) :
    (Tape.mk ring #[]).Holds (min src.ceiling h.length) h ∧
    Sufficient src ⟨ring,#[]⟩ h.length := by
  have seen : (Tape.mk ring #[]).Holds (min src.ceiling h.length) h :=
    ⟨h,ok.1,by simp⟩
  have direct := seen.bounds.1
  have cap := src.ctx.monotone (Nat.zero_le h.length)
  rw [← ceiling_eq] at cap
  exact ⟨seen,Nat.le_trans (by omega) direct⟩

theorem exact (ok : ring.Growing src.ceiling h) (old : Tracks) (k : Nat) (b : Block) :
    buffered src old ring h.length k b =
    (part src.ctx old h k b).map (fun z => (z.1.toArray,z.2)) := by
  obtain ⟨tape,space⟩ := enough ok
  rw [buffered,part]
  simp only [indexed_eq,show src.ctx.window = src.window from rfl,loop_eq _ _ _ tape space]
  split
  · cases lit : Literals.read old.tree (min k (blockLimit src.window)) b.payload with
    | none => rfl
    | some value =>
      obtain ⟨pool,tree,rest⟩ := value
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases seq : Seq.readSection old.tables rest with
      | none => rfl
      | some value =>
        obtain ⟨qs,tables⟩ := value
        simp only [Option.bind_some]
        cases done : execute src.ctx old.repeats h pool (min k (blockLimit src.window)) qs <;>
          simp [Tape.append]
  · cases plainBlock (min k (blockLimit src.window)) b <;> rfl

theorem ceiling_bound (src : Sources) : src.ceiling ≤ src.window := by
  rw [ceiling_eq];exact src.ctx.reach_bound _

end RCompress.Zstd.SplitReplay
