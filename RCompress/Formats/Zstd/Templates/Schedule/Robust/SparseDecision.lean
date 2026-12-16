import RCompress.Formats.Zstd.Templates.Schedule.Robust.TiedExit

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def candidates (s : State) (js : List Job) :=
  if work js < 242 then pool s js else states

def compareExits (s : State) (js : List Job) (l : Ledger) : Pair :=
  rank (relative l.view) (candidates s js)

theorem size (s : State) (js : List Job) :
    (candidates s js).length = min (work js+1) 242 := by
  rw [candidates]
  split
  · rw [entries];omega
  · rw [show states.length = 242 by simp [states]];omega

theorem shortlist (s : State) (js : List Job) :
    Leaders (benefit s js) (compareExits s js (run s js)) := by
  rw [compareExits,run_eq,readout]
  apply certify (ranked _ _)
  intro t absent
  have miss : t ∉ candidates s js :=
    fun h => absent (List.mem_append_left _ (List.mem_reverse.mpr h))
  unfold candidates at miss
  split at miss
  · exact zeroOutside miss
  · exact (miss (entry _)).elim

theorem onePass (s : State) (js : List Job) :
    let p := compareExits s js (run s js)
    p.decision = target (benefit s js) ∧ p.added = extraPrice (benefit s js) ∧
      p.limit = allowance (benefit s js) :=
  resolution (shortlist s js)

end Robust

end RCompress.Zstd.Templates.Schedule
