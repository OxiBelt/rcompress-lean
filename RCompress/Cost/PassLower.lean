import RCompress.Algorithms.PassRows

namespace RCompress.Deflate.Screen.Residual.Rows
open LZ

def positions (ts : List Token) := (List.range 8).countP fun p => quick p ts

theorem observations (ts : List Token) : positions ts = weight (consume start ts) := by
  rw [← population (legal first _),positions]
  exact congrArg (List.countP · _) (funext fun pos => (reply_eq ts pos).symm)

def prefixFor (r : Row) := realize (view r)

theorem arrival (r : Row) : consume start (prefixFor r) = view r :=
  enough (reach r).1

theorem actual (r : Row) {h : Bytes} (room : 257 ≤ h.length) :
    Valid h (prefixFor r) := localExpansion (regular _) room

theorem minimum {h : Bytes} (room : 257 ≤ h.length)
    (summarize : List Token → Nat) (report : Nat → List Token → Nat)
    (slots : Nat) (capacity : ∀ ts, Valid h ts → summarize ts < slots)
    (works : ∀ a b, Valid h (a++b) → report (summarize a) b = positions (a++b)) :
    count ≤ slots := by
  let idx (r : Row) := summarize (prefixFor r)
  have unique (i j : Row) (eq : idx i = idx j) : i = j := by
    have same : CountEq (view i) (view j) := by
      intro ts
      have valid (k : Row) : Valid h (prefixFor k++canonical ts) :=
        localExpansion (List.forall_mem_append.mpr ⟨regular _,localWords ts⟩) room
      have common : positions (prefixFor i++canonical ts) = positions (prefixFor j++canonical ts) :=
        (works _ _ (valid i)).symm.trans (by unfold idx at eq;rw [eq,works _ _ (valid j)])
      simpa only [observations,contiguous,arrival,rewrite] using common
    have sameSlot := (criterion (reach i).1 (reach j).1).mpr same
    exact Fin.ext ((reach i).2.symm.trans (sameSlot.trans (reach j).2))
  exact (Numbering.numbers count (by decide)).minimum idx unique slots
    (fun i => capacity _ (actual i room))

theorem lastSeven : (List.range 7).all (fun d =>
    let s := state (109+d)
    decide (s.sum = 81+d ∧ s.n = 10 ∧ weight s = 7-d)) := by decide +kernel

end RCompress.Deflate.Screen.Residual.Rows
