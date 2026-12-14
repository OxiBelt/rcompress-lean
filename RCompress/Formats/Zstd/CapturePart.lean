import RCompress.Formats.Zstd.Capture

namespace RCompress.Zstd.Retarget.Fused
open LZ SplitReplay

def step (src : Sources) (old : Tracks) (ring : Ring) (written k : Nat) (b : Block) :
    Option (Buffer × Tracks × Need) := do
  let cap := min k (blockLimit src.window)
  if b.kind = 2 then
    let (pool,tree,rest) ← Literals.read old.tree cap b.payload
    let (seqs,tables) ← Seq.readSection old.tables rest
    let (tape,r,need) ← capture src old.repeats ⟨ring,#[]⟩ written pool cap .zero seqs
    return (tape.out,⟨r,tree,tables⟩,(Need.fixed tape.out.size).join need)
  else
    let out ← plainBlock cap b
    return (out.toArray,old,.fixed b.size)

variable {src : Sources} {ring : Ring} {h : Bytes}

theorem step_eq (ok : ring.Growing src.ceiling h) (old : Tracks) (k : Nat) (b : Block) :
    step src old ring h.length k b =
      (do let (a,t) ← part src.ctx old h k b
          let f ← Projection.one (Projection.view old) h.length b
          return (a.toArray,t,f.need)) := by
  obtain ⟨tape,space⟩ := SplitReplay.enough ok
  rw [step,part,Projection.one]
  simp only [show src.ctx.window = src.window from rfl,indexed_eq,Projection.view]
  split
  next =>
    cases lit : Literals.read old.tree (min k (blockLimit src.window)) b.payload with
    | none => rfl
    | some pair =>
      obtain ⟨pool,tree,z⟩ := pair
      obtain ⟨_,a,good,eq⟩ := Literals.exact_read.mp lit
      have skipped : Projection.skipPool b.payload = some (pool.length,z) := by
        rw [eq,Projection.skip_exact good]
      simp only [Option.bind_eq_bind,Option.bind_some,skipped]
      cases seqs : Seq.readSection old.tables z with
      | none => rfl
      | some pair =>
        obtain ⟨qs,tables⟩ := pair
        simp only [Option.bind_some,capture_eq _ _ _ _ _ _ _ _ 0,
          loop_eq _ _ _ tape space,Option.bind_eq_bind]
        cases run : execute src.ctx old.repeats h pool (min k (blockLimit src.window)) qs with
        | none => rfl
        | some pair =>
          obtain ⟨xs,t⟩ := pair
          obtain ⟨a,probe,_,len,_⟩ := Footprint.of_execution (execute_iff.mp run).1
          have measured : Footprint.sweep h.length old.repeats pool.length .zero 0 qs = some a :=
            by rw [← Footprint.scan_eq] at probe; exact probe
          simp [measured,Footprint.scan_eq,probe,Tape.append,len]
  next =>
    cases plainBlock (min k (blockLimit src.window)) b <;> rfl

end RCompress.Zstd.Retarget.Fused
