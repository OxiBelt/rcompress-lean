import RCompress.Cost.GuardCoverage
import RCompress.Core.Numbering

namespace RCompress.Deflate.Screen.Residual
open LZ

abbrev Label := Fin size

def exampleFor (i : Label) := realize (representativeAt i.val)

theorem accessible (i : Label) : consume start (exampleFor i) = representativeAt i.val :=
  enough (slot i.isLt).1

theorem realized (i : Label) : number (consume start (exampleFor i)) = i.val := by
  rw [accessible,(slot i.isLt).2]

def Valid (h : Bytes) (ts : List Token) := ∃ x, Expands limits h ts x

theorem reachable (i : Label) {h : Bytes} (room : 257 ≤ h.length) :
    Valid h (exampleFor i) := localExpansion (regular _) room

/-- Even if the observation algorithm may see the entire continuation
    before answering, the initial summary needs all these classes.
    Only valid complete paths from this single history are used. -/
theorem minimum {h : Bytes} (room : 257 ≤ h.length)
    (summarize : List Token → Nat) (report : Nat → List Token → Nat → Bool)
    (count : Nat) (capacity : ∀ ts, Valid h ts → summarize ts < count)
    (works : ∀ a b, Valid h (a++b) → ∀ pos, report (summarize a) b pos = quick pos (a++b)) :
    size ≤ count := by
  let idx (i : Label) := summarize (exampleFor i)
  have unique (i j : Label) (same : idx i = idx j) : i = j := by
    have form (i : Label) := legal first (exampleFor i)
    have eq : key (consume start (exampleFor i)) = key (consume start (exampleFor j)) := by
      apply (exactLocal (form i) (form j)).mp
      intro ts small pos
      have ok (k : Label) : Valid h (exampleFor k++ts) :=
        localExpansion (List.forall_mem_append.mpr ⟨regular _,small⟩) room
      unfold idx at same
      rw [← contiguous,← contiguous,reply_eq,reply_eq,← works _ _ (ok i),← works _ _ (ok j),same]
    exact Fin.ext ((realized i).symm.trans ((congrArg index eq).trans (realized j)))
  exact (Numbering.numbers size (by decide)).minimum idx unique count
    (fun i => capacity _ (reachable i room))

theorem width {n : Nat} (space : size ≤ 2^n) : 10 ≤ n := by
  by_cases small : n ≤ 9
  · have bound := Nat.pow_le_pow_right (n := 2) (by decide) small
    unfold size at space;omega
  · omega

end RCompress.Deflate.Screen.Residual
