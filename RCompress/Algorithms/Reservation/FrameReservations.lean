import RCompress.Algorithms.Reservation.FrameScheduled
import RCompress.Algorithms.Reservation.BatchAggregate

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

/-- Trace of arrays actually transferred between blocks. No final
    array is committed. The last block still participates in decoding. -/
inductive Transfers (src : Sources) :
    Tracks → History → Nat → Nat → List Block → Batch.Chunks → Prop where
  | stop {t a n k bs} : bs.length ≤ 1 → Transfers src t a n k bs []
  | more {t u a n k b c bs payload rest} :
      buffered src t a.ring n k b = some (payload,u) →
      Transfers src u (Batch.push a payload) (n+payload.size) (k-payload.size) (c::bs) rest →
      Transfers src t a n k (b::c::bs) (payload::rest)

variable {src : Sources} {t u : Tracks} {a : History} {n k : Nat} {bs : List Block}
    {data : Bytes}

theorem extract (ok : run src t a n k bs = some (data,u)) :
    ∃ chunks tail, Transfers src t a n k bs chunks ∧
      chunks.length = bs.length-1 ∧ data = Batch.flatten chunks ++ tail := by
  induction bs generalizing a n k t data with
  | nil =>
    exact ⟨[],data,.stop (by simp),rfl,rfl⟩
  | cons b bs ih =>
    cases bs with
    | nil => exact ⟨[],data,.stop (by simp),rfl,rfl⟩
    | cons c cs =>
      rw [run] at ok
      obtain ⟨⟨bytes,next⟩,head,rest⟩ := Option.bind_eq_some_iff.mp ok
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at rest
      obtain ⟨⟨out,last⟩,body,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      obtain ⟨chunks,tail,trace,len,split⟩ := ih body
      refine ⟨bytes::chunks,tail,.more head trace,by simp [len],?_⟩
      rw [split]
      simp [Batch.flatten]

theorem traffic {limit : Nat} {s : Strategy} (ok : payload s src t limit bs = some (data,u)) :
    let init := Buffer.create (s.plan (ceiling src limit))
    ∃ chunks tail, Transfers src t init 0 limit bs chunks ∧ chunks.length = bs.length-1 ∧
      data = Batch.flatten chunks ++ tail ∧
      (Batch.cost init chunks).slots ≤ 4 * min (ceiling src limit) data.length ∧
      (Batch.cost init chunks).requests ≤ (Batch.cost init chunks).slots + (Batch.flatten chunks).length ∧
      (Batch.cost init chunks).peak ≤ 3 * min (ceiling src limit) data.length := by
  intro init
  obtain ⟨chunks,tail,trace,len,eq⟩ := extract ok
  have old := s.created (ceiling src limit)
  have charge := Batch.total old chunks
  have finished := (Batch.appended old chunks).charge
  rw [List.nil_append] at finished
  dsimp only at charge
  rw [finished] at charge
  have size := congrArg List.length eq
  rw [List.length_append] at size
  let i := min (ceiling src limit) (Batch.flatten chunks).length
  have cap : (atDemand i (s.plan (ceiling src limit))).within
      ⟨2*i,3*i,4*i⟩ := by
    rcases Nat.eq_zero_or_pos i with zero|pos
    · rw [zero,Reservation.zero];exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    · exact s.budget pos (Nat.min_le_left ..)
  unfold i at cap
  simp only [Bill.within] at cap
  refine ⟨chunks,tail,trace,len,eq,?_,charge.2.1,?_⟩
  all_goals unfold init;omega

end Frames

end Scheduled
end RCompress.LZ.Reservation
