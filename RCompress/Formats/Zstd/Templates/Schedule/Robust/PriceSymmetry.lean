import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExitMinimum

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

theorem reversedBound (s : State) (js : List Job) (t : State) :
    terminal t js.reverse s+credit t ≤ terminal s js t+credit s := by
  obtain ⟨_,path,eq⟩ := terminalPath s js t
  obtain ⟨_,rev,price⟩ := reversePrice path t
  rw [eq,price]
  exact Nat.add_le_add_right (terminalBound rev s) _

theorem symmetry (s : State) (js : List Job) (t : State) :
    terminal s js t+credit s = terminal t js.reverse s+credit t := by
  have other := reversedBound t js.reverse s
  rw [List.reverse_reverse] at other
  exact Nat.le_antisymm other (reversedBound s js t)

theorem plainReverse (js : List Job) : value none js = value none js.reverse := by
  have eq := symmetry none js none
  simpa only [free,credit,Nat.add_zero] using eq

theorem terminalDifference (s : State) (js : List Job) (t : State) :
    value s (js++[gate t])+credit s+offset s =
      value t (js.reverse++[gate s])+credit t+offset t := by
  rw [terminalQuote,terminalQuote]
  have := symmetry s js t
  omega

theorem reverseBase (s : State) (js : List Job) :
    value none (js.reverse++[gate s]) = value s js+credit s+offset s := by
  rw [terminalQuote]
  have h := symmetry s js none
  rw [free,credit] at h
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
