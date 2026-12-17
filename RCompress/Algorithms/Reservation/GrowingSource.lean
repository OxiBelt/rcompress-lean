import RCompress.Algorithms.Reservation.GrowingBank

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

/-- Shared references name positions before the *logical* window.
    A continuation after the dictionary slice may overlap itself. -/
theorem crossEq {t : LZ.Tape} {cap d j : Nat} {history : Bytes} {dict : LZ.Buffer}
    (ok : t.Holds cap history) (inside : j ≤ dict.size) (room : d ≤ t.available+j) (n : Nat) :
    cross t dict d j n =
      t.append (dictionaryHead dict j n ++ LZ.scalar (history ++ dictionaryHead dict j n) d (n-j)) := by
  let entry := dictionaryHead dict j n
  have unfoldCross : cross t dict d j n = (t.append entry).copy d (n-j) := by
    unfold cross LZ.Tape.append entry
    rw [← head_eq,Array.toArray_toList]
  rw [unfoldCross,← LZ.Tape.append_append]
  by_cases ends : n ≤ j
  · rw [Nat.sub_eq_zero_of_le ends,LZ.Tape.switch,LZ.Tape.serial,LZ.scalar,LZ.Tape.append_nil]
  · have size : entry.length = j := (head_size dict inside n).trans (Nat.min_eq_left (by omega))
    have fits : d ≤ (t.append entry).available := by
      simpa [LZ.Tape.available,LZ.Tape.append,size,Nat.add_assoc] using room
    exact (ok.append entry).copy fits [] (n-j)

variable {q : Settings} {c : Buffer.Control} {w : Nat} {sent : Bytes}
    {b : Bank} {h : History} {e : Environment}

theorem Aligned.reach (ok : Aligned q c (capacity e) sent b h) :
    min e.window h.bytes.size ≤ b.tape.available := by
  have le := ok.room.1
  unfold capacity at le
  omega

theorem Aligned.history (ok : Aligned q c (capacity e) sent b h)
    {d : Nat} (valid : d ≤ min e.window h.bytes.size) (n : Nat) :
    b.tape.copy d n = b.tape.append (LZ.scalar h.bytes.toList d n) :=
  ok.staged.tape.copy (Nat.le_trans valid ok.reach) [] n

theorem Aligned.dictionary (ok : Aligned q c (capacity e) sent b h)
    {d j : Nat} (address : d = min e.window h.bytes.size+j) (inside : j ≤ e.sources.lz.size)
    (n : Nat) :
    cross b.tape e.sources.lz d j n =
      let head := dictionaryHead e.sources.lz j n
      b.tape.append (head ++ LZ.scalar (h.bytes.toList ++ head) d (n-j)) :=
  crossEq ok.staged.tape inside (by rw [address];exact Nat.add_le_add_right ok.reach _) n

end RCompress.Brotli.Growth
