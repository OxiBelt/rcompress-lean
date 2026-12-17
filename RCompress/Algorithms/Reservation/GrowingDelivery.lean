import RCompress.Algorithms.Reservation.GrowingCommit

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

/-- Return the updated controller and bank together. No previous
    output list or permanent copy of the delivered bytes is needed. -/
def flush (c : Buffer.Control) (b : Bank) : Buffer.Control × Bank :=
  let a := Buffer.Batch.release c b.tape
  (a.control,⟨⟨a.ring,#[]⟩,b.size,b.recent⟩)

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}

theorem Aligned.flush (ok : Aligned q c w sent b h) (fit : b.size ≤ q.limit) :
    Aligned q (Growth.flush c b).1 w (sent++b.tape.out.toList) (Growth.flush c b).2 h := by
  have fresh := Buffer.Batch.verified ok.staged
  rw [← ok.bytes]
  refine ⟨fresh,?_,?_,?_,ok.recent⟩
  · rwa [Array.length_toList,← ok.size]
  · simp [Growth.flush]
  · rw [Array.length_toList];exact ok.size

theorem flush_size (c : Buffer.Control) (b : Bank) :
    (flush c b).2.size = b.size ∧ (flush c b).2.tape.out = #[] :=
  ⟨rfl,rfl⟩

theorem Aligned.used (ok : Aligned q c w sent b h) :
    b.tape.base.used = min w sent.length := by
  have u : b.tape.base.used = min (q.bound w) sent.length := ok.base.size.2.2
  have := ok.paid
  rw [u,Settings.bound];omega

theorem Aligned.reserved (ok : Aligned q c w sent b h) :
    b.tape.base.cells.size = c.bill.held ∧ b.tape.base.cells.size ≤ min w q.limit ∧
    c.bill = atDemand (min w sent.length) (q.plan w) := by
  have := ok.paid
  refine ⟨ok.base.size.1,ok.base.size.2.1,?_⟩
  rw [show min w sent.length = min (q.bound w) sent.length by unfold Settings.bound;omega]
  exact ok.base.charge

end RCompress.Brotli.Growth
