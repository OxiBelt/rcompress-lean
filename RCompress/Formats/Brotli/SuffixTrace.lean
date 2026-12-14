import RCompress.Formats.Brotli.SuffixCopy
import RCompress.Formats.Brotli.AddressCoding

namespace RCompress.Brotli.Retention
open Resize Wire

variable {e : Environment} {b k n : Nat} {h out : History} {op : Instruction}
  {c : Coding} {s : Categories} {ss : List Site} {bs : Bits}

theorem split {xs ys : List Site} :
    Preserves e.window e.sources.lz.size b k (xs++ys) ↔
      Preserves e.window e.sources.lz.size b k xs ∧ Preserves e.window e.sources.lz.size b k ys := by
  simp only [Preserves,List.forall_mem_append]
  grind

theorem copy_iff_same {v : Reference} (same : Preserves e.window e.sources.lz.size b k [site h v]) :
    CopySpec (change e b k) h v out ↔ CopySpec e h v out := by
  have le : out.bytes.size ≤ h.bytes.size+out.bytes.size := by omega
  have proof := congrArg (fun got => got = some out)
    (copy_same same.1 (same.2 _ (List.mem_singleton_self _)) out.bytes.size)
  exact iff_of_eq (by simpa only [copy_iff,le,and_true] using proof)

theorem applies_same (same : Preserves e.window e.sources.lz.size b k (sites h op)) :
    Applies (change e b k) h op out ↔ Applies e h op out := by
  cases ref : op.reference with
  | none => simp [Applies,ref]
  | some v =>
    rw [sites,ref] at same
    simp only [Applies,ref,copy_iff_same same]

theorem execute (tr : Traced e c s h n out bs ss)
    (same : Preserves e.window e.sources.lz.size b k ss) :
    Traced (change e b k) c s h n out bs ss := by
  induction tr with
  | endBlock yes => exact .endBlock yes
  | command size read good sem len _ ih =>
    obtain ⟨pre,tail⟩ := split.mp same
    exact .command size read good ((applies_same pre).mpr sem) len (ih tail)

theorem compressed (ok : CompressedTrace e h n out bs ss)
    (same : Preserves e.window e.sources.lz.size b k ss) :
    CompressedTrace (change e b k) h n out bs ss := by
  obtain ⟨_,_,_,_,pre,tr,rfl⟩ := ok
  exact ⟨_,_,_,_,pre,execute tr same,rfl⟩

end RCompress.Brotli.Retention
