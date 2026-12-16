import RCompress.Formats.Zstd.Templates.Schedule.Robust.PriceSymmetry

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

variable {s t : State} {ms : List Mark} {js : List Job}

theorem turn (optimal : Finishes s js t ms) :
    Finishes t js.reverse s (mirror js.length ms) := by
  obtain ⟨_,path,eq⟩ := optimal
  obtain ⟨_,rev,e⟩ := reversePrice path t
  have := symmetry s js t
  exact ⟨_,rev,by omega⟩

def backward (s : State) (js : List Job) := js.reverse++[gate s]
def invert (count : Nat) (ms : List Mark) := mirror count (unpad ms)
def witness (s : State) (js : List Job) (t : State) :=
  invert js.length (decisionAt t (backward s js))

theorem witnessed (s : State) (js : List Job) (t : State) :
    Finishes s js t (witness s js t) := by
  have result := turn (terminalPath t js.reverse s)
  rw [List.reverse_reverse,List.length_reverse] at result
  exact result

theorem coldStart (s : State) (js : List Job) :
    Optimum s js (witness s js none) (value s js) := by
  obtain ⟨n,p,eq⟩ := witnessed s js none
  rw [free,due,Nat.add_zero] at eq
  exact ⟨eq.symm ▸ p,(optimalAt s js).2⟩

end Robust

end RCompress.Zstd.Templates.Schedule
