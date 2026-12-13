import RCompress.Cost.Resident
import RCompress.Core.PullDriver

namespace RCompress.Zstd.Incremental
open Wire

/-- Suspended input bytes, excluding decoded numeric fields.
    The two branches using a countdown retain no skip payload. -/
def openingBytes : Start → Nat
  | .inl a => a.rev.length
  | .inr (_, .inr (.inl size)) => size.rev.length
  | .inr (_, .inr (.inr _)) => 0
  | .inr (_, .inl (.inl a)) => a.rev.length
  | .inr (_, .inl (.inr (_, .inl a))) => a.rev.length
  | .inr (_, .inl (.inr (_, .inr (_, .inl a)))) => a.rev.length
  | .inr (_, .inl (.inr (_, .inr (_, .inr (_, a))))) => a.rev.length

def heldBytes : Cursor → Nat
  | .fresh _ => 0
  | .pending _ (.inl start) => openingBytes start
  | .pending _ (.inr (.inr a)) => a.rev.length
  | .pending _ (.inr (.inl (.inl a))) => a.rev.length
  | .pending _ (.inr (.inl (.inr (_,s)))) => s.rev.length

theorem pocket {n : Nat} (a : Scanner.Pocket n) : a.rev.length < n :=
  (Scanner.pending_bound a).1

theorem start_bound (s : Start) : openingBytes s ≤ 7 := by
  match s with
  | .inl a | .inr (_, .inl (.inl a)) | .inr (_, .inl (.inr (_, .inl a))) |
    .inr (_, .inl (.inr (_, .inr (_, .inl a)))) |
    .inr (_, .inl (.inr (_, .inr (_, .inr (_, a))))) =>
      rw [openingBytes]
      have := pocket a;omega
  | .inr (_, .inr (.inl size)) => rw [openingBytes];have := size.short;omega
  | .inr (_, .inr (.inr _)) => exact Nat.zero_le _

theorem syntax_bound (s : Cursor) : heldBytes s ≤ 131071 := by
  match s with
  | .fresh _ => exact Nat.zero_le _
  | .pending _ (.inl start) => exact Nat.le_trans (start_bound start) (by decide)
  | .pending _ (.inr (.inr a)) | .pending _ (.inr (.inl (.inl a))) =>
    rw [heldBytes]
    have := pocket a;omega
  | .pending _ (.inr (.inl (.inr (_,a)))) =>
    rw [heldBytes]
    have := pocket a;omega

theorem drained (p : Policy) (k : Nat) (packets : List Bytes) :
    (machine p).chunks (initial k) packets = Zstd.decode p k packets.flatten := by
  rw [Driver.chunks_eq]
  exact file_eq ..

end RCompress.Zstd.Incremental
