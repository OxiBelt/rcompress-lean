import RCompress.Formats.Brotli.Snapshots.Pages.EndpointPair
import RCompress.Formats.Brotli.Snapshots.Pages.UnitsCost

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

theorem overlap (start a b : Nat) :
    IndexBits.needed start a + IndexBits.needed (start+a) b =
      IndexBits.needed start (a+b) + (if (start+a)%8 = 0 then 0 else 1) := by
  unfold IndexBits.needed
  have e : (start+a)%8 = (start%8+a)%8 := by rw [Nat.mod_add_mod]
  rw [e]
  have h := Nat.mod_lt (start%8+a) (by decide : 0 < 8)
  split <;> omega

def separateBytes (w : Nat) : Nat → Nat
  | 0 => IndexBits.needed 0 w
  | i+1 => IndexBits.needed (w*i) w + IndexBits.needed (w*(i+1)) w

def mergedBytes (w : Nat) : Nat → Nat
  | 0 => IndexBits.needed 0 w
  | i+1 => IndexBits.needed (w*i) (w+w)

theorem saved (w i : Nat) :
    separateBytes w i = mergedBytes w i + if w*i%8 = 0 then 0 else 1 := by
  cases i with
  | zero => simp [separateBytes,mergedBytes]
  | succ j =>
    rw [separateBytes,mergedBytes,Nat.mul_succ]
    exact overlap _ _ _

theorem five {w : Nat} (h : w ≤ 15) (i : Nat) : mergedBytes w i ≤ 5 := by
  cases i <;> simp only [mergedBytes,IndexBits.needed] <;> omega

theorem tight : mergedBytes 15 2 = 5 := by decide +kernel

theorem headerBound {u : Nat} (pos : 0 < u) {xs : List Nat} (few : ∀ x ∈ xs, x < 16)
    (len : xs.length ≤ 32768) (j : Nat) :
    mergedBytes (build u xs).index.stride j ≤ 5 := by
  rw [indexOf]
  exact five (Nat.le_trans (Nat.le_of_eq (endWidth _)) (maxEntry pos few len).2.2) j

end Ends

end RCompress.Brotli.Snapshots.Page
