import RCompress.Core.RingCommit
import RCompress.Algorithms.Indexed

namespace RCompress.LZ

/-- Output owned by the current call doubles as the newest part
    of the LZ history. The rolling array is immutable until a cut. -/
structure Tape where
  base : Ring
  out : Buffer := #[]
  deriving Repr, BEq

namespace Tape

def init (w : Nat) (h : Bytes) : Tape := ⟨Ring.start w h,#[]⟩

def available (s : Tape) := s.base.used+s.out.size

def back (s : Tape) (d : Nat) : UInt8 :=
  if d ≤ s.out.size then s.out[s.out.size-d]?.getD 0 else s.base.read (d-s.out.size)

def add (s : Tape) (x : UInt8) : Tape := {s with out := s.out.push x}

def append (s : Tape) (xs : Bytes) : Tape := {s with out := s.out ++ xs.toArray}

def release (s : Tape) : Tape := ⟨s.base.commit s.out,#[]⟩

def Holds (s : Tape) (w : Nat) (h : Bytes) :=
  ∃ prior, s.base.Holds w prior ∧ h = prior ++ s.out.toList

variable {s : Tape} {w d : Nat} {h : Bytes}

theorem initial (w : Nat) (h : Bytes) : (init w h).Holds w h :=
  ⟨h,Ring.restored ..,by simp [init]⟩

theorem Holds.space (o : s.Holds w h) : s.base.cells.size = w ∧
    s.base.cursor < max 1 w ∧ s.base.used ≤ w := by
  obtain ⟨_,ok,_⟩ := o
  exact ⟨ok.capacity,ok.cursor,ok.used ▸ Nat.min_le_left ..⟩

theorem Holds.can (o : s.Holds w h) (small : d ≤ w) : d ≤ s.available ↔ d ≤ h.length := by
  obtain ⟨prior,ok,rfl⟩ := o
  rw [available,ok.used,List.length_append,Array.length_toList (xs := s.out)];omega

theorem Holds.back (o : s.Holds w h) (small : d ≤ w) (le : d ≤ h.length) :
    s.back d = h[h.length-d]?.getD 0 := by
  obtain ⟨prior,ok,rfl⟩ := o
  rw [List.length_append,Array.length_toList (xs := s.out)] at le
  rw [Tape.back,List.length_append,Array.length_toList (xs := s.out)]
  split
  next here =>
    rw [List.getElem?_append_right (by omega),Array.getElem?_toList,
      show prior.length+s.out.size-d-prior.length = s.out.size-d by omega]
  next old =>
    have bound : d-s.out.size ≤ s.base.used := by rw [ok.used];omega
    rw [List.getElem?_append_left (by omega),ok.lookup _ (by omega) bound,
      show prior.length-(d-s.out.size) = prior.length+s.out.size-d by omega]

theorem Holds.add (o : s.Holds w h) (x : UInt8) : (s.add x).Holds w (h++[x]) := by
  obtain ⟨prior,ok,rfl⟩ := o
  exact ⟨prior,ok,by simp [Tape.add,List.append_assoc]⟩

theorem Holds.append (o : s.Holds w h) (xs : Bytes) : (s.append xs).Holds w (h++xs) := by
  obtain ⟨prior,ok,rfl⟩ := o
  exact ⟨prior,ok,by simp [Tape.append,List.append_assoc]⟩

theorem Holds.release (o : s.Holds w h) : s.release.Holds w h := by
  obtain ⟨prior,ok,rfl⟩ := o
  exact ⟨_,ok.commit s.out,by simp [Tape.release]⟩

theorem Holds.retain (o : s.Holds w h) : s.release.base.retained = LZ.retain w h := by
  obtain ⟨prior,ok,rfl⟩ := o
  exact (ok.commit s.out).retained

@[simp] theorem append_nil (s : Tape) : s.append [] = s := by simp [append]
theorem append_append (s : Tape) (xs ys : Bytes) :
    (s.append xs).append ys = s.append (xs++ys) := by simp [append]
theorem append_cons (s : Tape) (x : UInt8) (xs : Bytes) :
    s.append (x::xs) = (s.add x).append xs := by simp [append,add]

theorem out_append (s : Tape) (xs : Bytes) :
    (s.append xs).out.toList = s.out.toList ++ xs := by simp [append]

theorem out_size (s : Tape) (xs : Bytes) :
    (s.append xs).out.size = s.out.size + xs.length := by simp [append]

end Tape
end RCompress.LZ
