import RCompress.Algorithms.TapeFront
import RCompress.Core.RingBulk

namespace RCompress.LZ.Tape

/-- The accessible source consists of the occupied ring followed by
    the entire as-yet-undelivered output. Its length may exceed the
    window or be smaller than the requested capacity. -/
def Staged (s : Tape) (w : Nat) (prior h : Bytes) :=
  s.base.Growing w prior ∧ h = prior ++ s.out.toList

variable {s : Tape} {w d n : Nat} {prior h : Bytes}

theorem Staged.size (ok : s.Staged w prior h) :
    s.base.cells.size = min w prior.length ∧ s.base.used = min w prior.length ∧
      h.length = prior.length+s.out.size := by
  obtain ⟨ring,rfl⟩ := ok
  exact ⟨ring.1.capacity,by rw [ring.1.used];omega,by simp⟩

theorem Staged.available (ok : s.Staged w prior h) :
    min w h.length ≤ s.available ∧ s.available ≤ h.length := by
  have := ok.size
  rw [Tape.available];omega

theorem Staged.holds (ok : s.Staged w prior h) : s.Holds (min w prior.length) h :=
  ⟨prior,ok.1.1,ok.2⟩

theorem Staged.read (ok : s.Staged w prior h) (room : d ≤ s.available) :
    s.back d = h[h.length-d]?.getD 0 := ok.holds.reach room

theorem Staged.add (ok : s.Staged w prior h) (x : UInt8) : (s.add x).Staged w prior (h++[x]) :=
  ⟨ok.1,by simp [Tape.add,ok.2]⟩

theorem Staged.append (ok : s.Staged w prior h) (xs : Bytes) :
    (s.append xs).Staged w prior (h++xs) := ⟨ok.1,by simp [Tape.append,ok.2]⟩

theorem Staged.replay (ok : s.Staged w prior h) (fits : d ≤ s.available) (n : Nat) :
    s.copy d n = s.append (scalar h d n) :=
  ok.holds.copy fits [] n

def drain (s : Tape) (w : Nat) : Tape := ⟨s.base.bulk w s.out,#[]⟩

theorem Staged.drain (ok : s.Staged w prior h) : (s.drain w).Staged w h h := by
  obtain ⟨live,rfl⟩ := ok
  exact ⟨live.bulk _,by simp [Tape.drain]⟩

end RCompress.LZ.Tape
