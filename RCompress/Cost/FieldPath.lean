import RCompress.Cost.BurstBound
import RCompress.Formats.Zstd.FSE.PackedBridge

namespace RCompress.Zstd.FSE.Fields
open Wire
open Compact (Entries)

variable {w n : Nat} {d : FieldCursor} {m : Nat} {xs tail : Bytes}

theorem runPath (le : 2 ≤ w) {c : FieldCursor} {amount : Nat}
    (hit : skip amount c = some (n,d)) : Path w c d := by
  rw [skip] at hit
  split at hit
  next u step => exact .join (.skipByte step) (runPath le hit)
  next =>
    split at hit
    · contradiction
    next x r step =>
      split at hit
      · cases hit;exact .request le step
      · exact .join (.request le step) (runPath le hit)
termination_by c.stream.length
decreasing_by
  · apply faster;assumption
  · apply less;assumption

theorem walkPath (lo : 2 ≤ w) {mass start : Nat} {c : FieldCursor} {before after : Entries}
    (cap : mass ≤ 2^w) (hit : loop mass start before c = some (n,after,d)) :
    c = d ∨ Path w c d := by
  rw [loop] at hit;split at hit
  · cases hit;exact .inl rfl
  next nz =>
    split at hit
    · contradiction
    next x r tag =>
      have init := Path.bound (by omega) cap tag
      have small := progress tag (Nat.pos_of_ne_zero nz)
      split at hit
      next =>
        split at hit
        · contradiction
        next z t step =>
          have reads := init.join (runPath lo step)
          have sub := afterSkip step
          rcases walkPath lo cap hit with rfl|path
          · exact .inr reads
          · exact .inr (reads.join path)
      next =>
        have shrink := Nat.le_trans (Nat.sub_le mass (frequency x).natAbs) cap
        rcases walkPath lo shrink hit with rfl|path
        · exact .inr init
        · exact .inr (init.join path)
termination_by c.stream.length
decreasing_by all_goals omega

theorem tablePath {limit : Option Nat} {t : Table} (enough : 4 ≤ w)
    (ok : readTable w limit xs = some (t,tail)) :
    ∃ d, Path w (FieldCursor.begin xs) d ∧ d.rest = tail ∧
      xs.length = (xs.length - tail.length) + tail.length := by
  obtain ⟨⟨v,c⟩,field,more⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at more;split at more
  next cap =>
    obtain ⟨⟨n,es,last⟩,run,result⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at result;split at result
    next =>
      cases result
      have init := Path.request enough field
      have path : Path w (FieldCursor.begin xs) last := by
        rcases walkPath (by omega : 2 ≤ w) (Nat.pow_le_pow_right (by decide : 0 < 2) cap) run with
          rfl|next
        · exact init
        · exact init.join next
      exact ⟨_,path,rfl,(Nat.sub_add_cancel path.suffix.length_le).symm⟩
    next => contradiction
  next => contradiction

end RCompress.Zstd.FSE.Fields
