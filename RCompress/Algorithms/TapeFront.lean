import RCompress.Algorithms.TapeCopy

namespace RCompress.LZ.Tape

variable {s : Tape} {w d : Nat} {h : Bytes}

theorem Holds.bounds (ok : s.Holds w h) :
    min w h.length ≤ s.available ∧ s.available ≤ h.length := by
  obtain ⟨old,valid,rfl⟩ := ok
  rw [available,valid.used,List.length_append,Array.length_toList (xs := s.out)];omega

/-- At a commit boundary the ring may hold fewer than d bytes.
    Before committing, current output extends the addressable range. -/
theorem Holds.reach (ok : s.Holds w h) (le : d ≤ s.available) :
    s.back d = h[h.length-d]?.getD 0 := by
  obtain ⟨prior,valid,rfl⟩ := ok
  rw [available] at le
  rw [Tape.back,List.length_append,Array.length_toList (xs := s.out)]
  split
  next localData =>
    rw [List.getElem?_append_right (by omega),Array.getElem?_toList,
      show prior.length+s.out.size-d-prior.length = s.out.size-d by omega]
  next remote =>
    have bound : d-s.out.size ≤ s.base.used := by omega
    have := valid.used
    rw [List.getElem?_append_left (by omega),valid.lookup _ (by omega) bound,
      show prior.length-(d-s.out.size) = prior.length+s.out.size-d by omega]

theorem Holds.copy (ok : s.Holds w h) (le : d ≤ s.available)
    (front : Bytes) (n : Nat) : s.copy d n = s.append (scalar (front++h) d n) := by
  rw [switch]
  induction n generalizing s h with
  | zero => simp [serial,scalar]
  | succ n ih =>
    have enough := ok.bounds.2
    rw [serial,ok.reach le,scalar,List.length_append,List.getElem?_append_right (by omega),
      show front.length+h.length-d-front.length = h.length-d by omega,
      List.append_assoc,append_cons]
    exact ih (ok.add _) (by simp only [available,Tape.add,Array.size_push] at le ⊢;omega)

/-- Prefix of a copy coming from an immutable dictionary, followed
    by the ordinary ring / local split. -/
def graft (s : Tape) (dict : Buffer) (written d n : Nat) :=
  let head := min (d-written) n
  let first := dict.size + written - d
  let inside := dict.extract first (first+head)
  let start := {s with out := s.out ++ inside}
  start.copy d (n-head)

theorem slice (dict : Buffer) (i n : Nat) :
    (dict.extract i (i+n)).toList = (dict.toList.drop i).take n := by
  rw [Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left]

theorem takeDictionary (s : Tape) (dict : Buffer) (written d n : Nat)
    (past : written < d) (fits : d ≤ dict.size+written) :
    graft s dict written d (n+1) =
      graft (s.add (dict[dict.size+written-d]?.getD 0)) dict (written+1) d n := by
  unfold graft
  dsimp only
  have head : min (d-written) (n+1) = min (d-(written+1)) n+1 := by omega
  have pos : dict.size+written-d < dict.size := by omega
  rw [head,Nat.succ_sub_succ_eq_sub,
    show dict.size+(written+1)-d = dict.size+written-d+1 by omega]
  congr 2
  rw [← Array.toList_inj,Array.toList_append,Array.toList_append,slice,slice]
  rw [List.drop_eq_getElem_cons (by simpa : dict.size+written-d < dict.toList.length),
    List.take_succ_cons]
  simp [add,Array.getElem?_eq_getElem pos]

@[simp] theorem emptySlice (dict : Buffer) (i : Nat) : dict.extract i i = #[] := by
  rw [← Array.toList_inj,Array.toList_extract,List.extract_eq_take_drop]
  simp

theorem graft_eq (dict : Buffer) (n : Nat) (ok : s.Holds w h)
    (avail : min d h.length ≤ s.available) (fits : d ≤ dict.size+h.length) :
    s.graft dict h.length d n = s.append (scalar (dict.toList ++ h) d n) := by
  induction n generalizing s h with
  | zero => simp [graft,switch,serial,scalar]
  | succ n ih =>
    by_cases localData : d ≤ h.length
    · have le : d ≤ s.available := by omega
      simpa [graft,Nat.sub_eq_zero_of_le localData] using ok.copy le dict.toList (n+1)
    · rw [takeDictionary _ _ _ _ _ (by omega) fits,scalar,List.length_append,
        Array.length_toList (xs := dict),List.getElem?_append_left (by simp;omega),
        Array.getElem?_toList,List.append_assoc,append_cons]
      have next := ih (ok.add (dict[dict.size+h.length-d]?.getD 0))
        (by simp [available,add] at avail ⊢;omega) (by simp;omega)
      rw [List.length_append,List.length_singleton] at next
      exact next

end RCompress.LZ.Tape
