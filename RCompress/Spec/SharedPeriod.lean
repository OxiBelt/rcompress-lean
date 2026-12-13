import RCompress.Pipeline.BrotliTransfer
import RCompress.Algorithms.Periodic

namespace RCompress.Brotli.Rolling
open LZ

def fullView (dict : Buffer) (w : Nat) (h : Bytes) := dict.toList ++ retain w h

theorem wrapBoth (w : Nat) (h : Bytes) :
    let s := Tape.mk (Ring.wrap (retain w h).toArray) #[]
    s.Staged w h h ∧ s.Holds (min w h.length) (retain w h) := by
  let t := Ring.wrap (retain w h).toArray
  have ok : t.Growing w h := Ring.packed (by simp)
  have same : t.Growing w (retain w h) := by
    apply Ring.packed
    rw [List.toList_toArray]
    have le : (retain w h).length ≤ w := by rw [retain_length];omega
    have eq : ∀ x : Bytes, x.length ≤ w → retain w x = x :=
      fun x lo => by simp [retain,Nat.sub_eq_zero_of_le lo]
    exact (eq _ le).symm
  refine ⟨⟨ok,by simp⟩,?_⟩
  exact ⟨retain w h,by simpa using same.1,by simp⟩

variable {w d j : Nat} {h : Bytes} {dict : Buffer}

/-- A shared cut behaves like one uninterrupted virtual source.
    The chronological suffix after the dictionary is the window
    present before the copy began. -/
theorem fullCopy (fit : j ≤ dict.size) (offset : d = min w h.length+j) (n : Nat) :
    dictionaryHead dict j n ++ scalar (h ++ dictionaryHead dict j n) d (n-j) =
      scalar (fullView dict w h) d n := by
  let s := Tape.mk (Ring.wrap (retain w h).toArray) #[]
  obtain ⟨staged,limited⟩ := wrapBoth w h
  have avail : s.available = min w h.length := by simp [s,Tape.available,Ring.wrap]
  have first := crossed staged fit (d := d) (by change d ≤ s.available+j;omega) n
  have second := Tape.graft_eq (d := d) dict n limited
    (by change _ ≤ s.available;rw [retain_length];omega)
    (by rw [retain_length];omega)
  rw [graft _ _ _ _ _ (by omega : j ≤ d)] at first
  rw [retain_length,← show d-j = min w h.length by omega] at second
  have out := congrArg (fun a => Tape.out a |>.toList) (first.symm.trans second)
  simpa [Tape.out_append,fullView] using out

theorem equivalent (fit : j ≤ dict.size) (offset : d = min w h.length+j)
    (pos : 0 < d) (n : Nat) :
    (fromDictionary dict h.toArray d j n).toList = h ++ periodic (fullView dict w h) d n := by
  have le : d ≤ (fullView dict w h).length := by
    simp only [fullView,List.length_append,Array.length_toList,retain_length];omega
  rw [dictionary_replay,periodic_eq_scalar pos le]
  simp only [List.append_assoc,fullCopy fit offset]

end RCompress.Brotli.Rolling
