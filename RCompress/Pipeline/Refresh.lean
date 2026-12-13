import RCompress.Spec.CycleReplay
import RCompress.Spec.PullSchedule

namespace RCompress.Brotli.Rolling
open LZ

def freeze (s : Ring) (dict : Buffer) (d : Nat) : Snapshot :=
  ⟨⟨s,#[]⟩,dict,d-s.used,min d s.used⟩

def refresh (s : Ring) (dict : Buffer) (w d n : Nat) : Ring :=
  if s.cells.size = w then Rotate.finish s dict d n
  else s.bulk w ((freeze s dict d).pull (n-w) (min n w))

def traffic (used w d n : Nat) :=
  if used = w then Rotate.optimum w d n else min n w

variable {w d n : Nat} {h : Bytes} {dict : Buffer} {s : Ring}

theorem dwell (s : Ring) (dict : Buffer) (d : Nat) : (freeze s dict d).period = d := by
  simp only [freeze,Snapshot.period];omega

theorem source (old : s.Growing w h) (pos : 0 < d) (fit : d ≤ min w h.length + dict.size) :
    (freeze s dict d).Valid h := by
  have size := old.1.used
  refine ⟨⟨w,h,old,by simp [freeze]⟩,?_,?_,by rwa [dwell]⟩
  · simp only [freeze];omega
  · simp [freeze,Tape.available];omega

theorem trimPrefix (h older : Bytes) {d : Nat} (inside : d ≤ h.length) :
    retain d (older++h) = retain d h := by
  rw [retain,List.length_append,show older.length+h.length-d = older.length+(h.length-d)
    by omega,← List.drop_drop,List.drop_left];rfl

theorem frozen (old : s.Growing w h) (pos : 0 < d) (fit : d ≤ min w h.length + dict.size)
    (n : Nat) :
    (freeze s dict d).read 0 n = periodic (fullView dict w h) d n := by
  have ok := source old pos fit
  have le := ok.enough.2
  rw [dwell] at le
  rw [ok.scalar,dwell,← periodic_eq_scalar pos le]
  apply Rotate.periodCongr pos le
  have used : s.used = min w h.length := by rw [old.1.used];omega
  simp only [Snapshot.seed,freeze,used,fullView]
  by_cases localOnly : d ≤ min w h.length
  · rw [Nat.min_eq_left localOnly,trimPrefix _ _ (by rw [retain_length];omega),
      trimPrefix _ _ (by rw [retain_length];omega)]
    have eq (x : Nat) (enough : d ≤ x) :
        retain d (retain x h) = retain d h := by
      rw [retain,retain_length,retain,List.drop_drop]
      congr 1;omega
    rw [eq d (Nat.le_refl _),eq w (by omega)]
  · rw [Nat.min_eq_right (by omega : min w h.length ≤ d)]
    have same : retain (min w h.length) h = retain w h := by
      unfold retain;congr 1;omega
    rw [same]

theorem drained (old : s.Growing w h) (a : Snapshot) (n : Nat) :
    (s.bulk w (a.pull (n-w) (min n w))).Growing w (h++a.read 0 n) := by
  have available (off m : Nat) : (a.read off m).length = m := by simp [Snapshot.read]
  have size (off m : Nat) : (a.pull off m).size = m := by
    rw [← Array.length_toList,Snapshot.result,available]
  by_cases short : n ≤ w
  · rw [Nat.sub_eq_zero_of_le short,Nat.min_eq_left short]
    simpa only [Snapshot.result] using old.bulk (a.pull 0 n)
  · rw [Nat.min_eq_right (by omega : w ≤ n),Ring.bulk,size,ite_eq_left (Nat.le_refl _)]
    apply Ring.packed
    rw [Nat.sub_self,Array.toList_extract,List.extract_eq_take_drop,List.drop_zero,Nat.sub_zero,
      List.take_of_length_le (by simp [size]),Snapshot.result,retain,List.length_append,available,
      show h.length+n-w = h.length+(n-w) by omega,← List.drop_drop,List.drop_left]
    have split := a.split 0 (n-w) w
    rw [Nat.sub_add_cancel (by omega : w ≤ n),Nat.zero_add] at split
    rw [split,List.drop_append,available,Nat.sub_self,List.drop_zero,
      List.drop_eq_nil_of_le (Nat.le_of_eq (available 0 (n-w))),List.nil_append]

theorem refreshed (old : s.Growing w h) (room : 0 < w) (pos : 0 < d)
    (fit : d ≤ min w h.length + dict.size) (n : Nat) :
    (refresh s dict w d n).Growing w (h++(freeze s dict d).read 0 n) := by
  rw [refresh]
  split
  next full =>
    have := old.1.capacity
    rw [frozen old pos fit]
    exact Rotate.refresh old (by omega) room pos (by omega) _
  next => exact drained old _ n

end RCompress.Brotli.Rolling
