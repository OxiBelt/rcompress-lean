import RCompress.Formats.Zstd.ArchiveFront

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

variable {p : Policy} {g : Goal} {xs out : Bytes} {ps : List Piece}
  {allow : Select} {cap : Nat}

theorem emit_exists (ok : Collected p g ps xs out) (ne : xs ≠ []) :
    (emit ps allow cap).isSome = true ↔ ∃ c, Offered ps allow c ∧ c.peak ≤ cap := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨ys,c⟩,got⟩
    obtain ⟨mem,le,_⟩ := output ok ne got
    exact ⟨c,(front.mp mem).1,le⟩
  · rintro ⟨_,⟨_,real,rfl⟩,le⟩
    obtain ⟨_,⟨headers,used,rfl⟩,less⟩ := complete real
    have fit := Nat.le_trans less.2 le
    obtain ⟨rs,path⟩ := available ⟨used,fit⟩
    obtain ⟨wire,done,_⟩ := preserves ok ne (sound (best path).1.1)
    exact ⟨(wire,shifted ps (bill fee rs)),by rw [emit,path]; simp [done]⟩

def rewrite (p : Policy) (g : Goal) (k : Nat) (allow : Select) (cap : Nat) (xs : Bytes) :
    Option (Bytes × Bill) := do
  let pieces ← prepare p g k xs
  emit pieces allow cap

/-- Replaying the rewritten stream with the original credit gives
    the same accepted output under every required rule. -/
theorem replay {k : Nat} {data : Bytes} {c : Bill}
    (hit : rewrite p g k allow cap xs = some (data,c)) (rule : WindowRule)
    (want : g.requires rule) :
    ∃ ys, decode p k xs = some ys ∧ decode (g.apply p rule) k data = some ys ∧
      c.peak ≤ cap ∧ data.length = c.bytes := by
  obtain ⟨pieces,ready,done⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ne,ys,valid,le⟩ := prepare_iff.mp ready
  obtain ⟨_,cheap,sz,sem⟩ := output valid ne done
  exact ⟨ys,(decode_iff p ..).mpr ⟨⟨ne,valid.shape.2⟩,le⟩,
    (decode_iff _ ..).mpr ⟨sem rule want,le⟩,cheap,sz⟩

end RCompress.Zstd.Retarget.Archive
