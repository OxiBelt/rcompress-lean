import RCompress.Core.Tape

namespace RCompress.LZ.Tape

def serial (s : Tape) (d : Nat) : Nat → Tape
  | 0 => s
  | n+1 => serial (s.add (s.back d)) d n

def earlier (s : Tape) (d : Nat) : Nat → Tape
  | 0 => s
  | n+1 => earlier (s.add (s.base.read (d-s.out.size))) d n

def headCount (w d n : Nat) := min (d-w) n

/-- The ring source interval is a prefix of the copy.
    Everything after the switch is a local distance-d copy. -/
def copy (s : Tape) (d n : Nat) :=
  let m := headCount s.out.size d n
  let t := earlier s d m
  {t with out := appendCopy t.out d (n-m)}

variable {s : Tape} {w d : Nat} {h : Bytes}

theorem local_only (localData : d ≤ s.out.size) (n : Nat) :
    serial s d n = {s with out := appendCopy s.out d n} := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [serial,ih (by simp [add];omega),back,ite_eq_left localData,appendCopy]
    rfl

theorem switch (s : Tape) (d n : Nat) : copy s d n = serial s d n := by
  induction n generalizing s with
  | zero => simp [copy,headCount,earlier,appendCopy,serial]
  | succ n ih =>
    by_cases inside : d ≤ s.out.size
    · rw [local_only inside]
      simp [copy,headCount,Nat.sub_eq_zero_of_le inside,earlier]
    · let t := s.add (s.base.read (d-s.out.size))
      have eq : headCount s.out.size d (n+1) = headCount t.out.size d n+1 := by
        simp only [headCount,t,add,Array.size_push];omega
      rw [copy,eq,earlier,Nat.succ_sub_succ_eq_sub,serial,back,ite_eq_right inside]
      exact ih t

theorem encoded (ok : s.Holds w h) (small : d ≤ w) (le : d ≤ h.length)
    (n : Nat) : copy s d n = s.append (scalar h d n) := by
  rw [switch]
  induction n generalizing s h with
  | zero => simp [serial,scalar]
  | succ n ih =>
    rw [serial,ok.back small le,scalar,append_cons]
    exact ih (ok.add _) (by simp;omega)

theorem out_earlier (s : Tape) (d n : Nat) :
    (earlier s d n).out.size = s.out.size+n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [earlier,ih];simp [add];omega

theorem switch_point (length d n i : Nat) (lt : i < n) :
    i < headCount length d n ↔ length+i < d := by unfold headCount;omega

theorem size (s : Tape) (d n : Nat) :
    (copy s d n).out.size = s.out.size+n := by
  simp only [copy,appendCopy_size,out_earlier,headCount];omega

end RCompress.LZ.Tape
