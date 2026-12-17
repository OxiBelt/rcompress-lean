import RCompress.Algorithms.Reservation.GrowingSource

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire
open Resume
variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}
    {effect : Effect} {op : Instruction} {k : Nat}

theorem Aligned.commit (ok : Aligned q c (capacity e) sent b h)
    (safe : access e h.bytes.size effect) :
    Aligned q c (capacity e) sent (b.commit e effect) (effect.commit e h) := by
  cases effect with
  | inserted => exact ok
  | word xs => exact ok.add _
  | history v =>
    simp only [Bank.commit,Effect.commit,ok.history safe]
    exact ⟨ok.base,ok.paid,by simp only [LZ.appendCopy_list,LZ.Tape.out_append,← List.append_assoc,
      ← ok.bytes],ok.delivered,congrArg (fun r : Recent => r.record v.tag v.distance) ok.recent⟩
  | shared v j =>
    simp only [Bank.commit,Effect.commit,ok.dictionary safe.1 safe.2]
    refine ⟨ok.base,ok.paid,?_,ok.delivered,congrArg (fun r : Recent => r.record v.tag v.distance)
      ok.recent⟩
    simp only [dictionary_replay,LZ.Tape.out_append,ok.bytes,List.append_assoc]

theorem Aligned.issue (ok : Aligned q c (capacity e) sent b h)
    (hit : prepare e b.size k op = some effect) :
    Aligned q c (capacity e) sent ((b.add op.literals).commit e effect)
      (effect.commit e (h.put op.literals)) := by
  apply (ok.add _).commit
  rw [ok.size] at hit
  simpa [History.put] using permitted hit

end RCompress.Brotli.Growth
