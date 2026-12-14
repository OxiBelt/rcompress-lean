import RCompress.Formats.Brotli.Body
import RCompress.Formats.Brotli.AddressCopy

namespace RCompress.Brotli.Resize
open Wire

/-- Annotate a finite command derivation with the actual resolved
    source sites. The executable pass need not retain this list. -/
inductive Traced (e : Environment) (c : Coding) :
    Categories → History → Nat → History → Bits → List Site → Prop where
  | endBlock {s : Categories} {h} : s.covered = true → Traced e c s h 0 h [] []
  | command {s h k op a next result b tail} :
    0 < k → (plan e c s h k).accepts op a → op.sized →
    Applies e h op next → next.bytes.size ≤ h.bytes.size + k →
    Traced e c op.categories next (k-(next.bytes.size-h.bytes.size)) result b tail →
    Traced e c s h k result (a ++ b) (sites h op ++ tail)

variable {e : Environment} {c : Coding} {s : Categories} {h result : History}
  {k w : Nat} {bits : Bits} {ss : List Site}

theorem Traced.erase (run : Traced e c s h k result bits ss) :
    Body e c s h k result bits := by
  induction run with
  | endBlock done => exact .endBlock done
  | command size cmd valid action limit _ ih => exact .command size cmd valid action limit ih

theorem Traced.transfer (run : Traced e c s h k result bits ss)
    (ok : Stable e.sources.lz.size e.window w ss) :
    Traced (resize e w) c s h k result bits ss := by
  induction run with
  | endBlock done => exact .endBlock done
  | @command s h k op a next finalState b tail pos cmd valid sem room _ ih =>
    rw [Stable,List.forall_mem_append] at ok
    have eq := characterize.mp ok.1
    rw [account] at eq
    exact .command pos cmd valid ((applies eq).mpr sem) room (ih ok.2)

/-- Every site is bounded by the original output count, even on
    silent transforms whose result contains no bytes. -/
theorem Traced.bounded (run : Traced e c s h k result bits ss) :
    bound ss ≤ result.bytes.size := by
  induction run with
  | endBlock => exact Nat.zero_le _
  | @command s h k op a next finalState b tail pos cmd valid sem room later ih =>
    have top := later.erase.size
    have grown := sem.grows
    rw [append,account]
    apply Nat.max_le.mpr
    refine ⟨?_,ih⟩
    unfold charge
    split <;> omega

end RCompress.Brotli.Resize
