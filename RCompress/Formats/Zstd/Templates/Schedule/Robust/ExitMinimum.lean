import RCompress.Formats.Zstd.Templates.Schedule.Robust.BoundaryCondition
import RCompress.Formats.Zstd.Templates.Schedule.Robust.RealContinuations

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def terminal (s : State) (js : List Job) (t : State) :=
  value s (js++[gate t])-offset t

def Finishes (s : State) (js : List Job) (t : State) (ms : List Mark) :=
  ∃ n, Route s js ms n ∧ terminal s js t = n+due (exitState s ms) t

variable {s t : State} {js : List Job} {ms : List Mark} {n : Nat}

theorem terminalQuote (s : State) (js : List Job) (t : State) :
    value s (js++[gate t]) = terminal s js t+offset t := by
  obtain ⟨n,_,eq⟩ := shortened s js (gate t)
  rw [one] at eq
  unfold terminal
  omega

theorem terminalBound (path : Route s js ms n) (t : State) :
    terminal s js t ≤ n+due (exitState s ms) t := by
  have c := candidate path [gate t]
  rw [one,terminalQuote] at c
  omega

theorem terminalPath (s : State) (js : List Job) (t : State) :
    Finishes s js t (unpad (decisionAt s (js++[gate t]))) := by
  obtain ⟨n,run,eq⟩ := shortened s js (gate t)
  rw [one,terminalQuote] at eq
  exact ⟨n,run,by omega⟩

theorem terminalRange (s : State) (js : List Job) (t : State) :
    value s js ≤ terminal s js t ∧ terminal s js t ≤ value s js+credit t := by
  obtain ⟨n,run,eq⟩ := terminalPath s js t
  have opt := optimalAt s js
  have := opt.2 _ _ run
  exact ⟨by omega,Nat.le_trans (terminalBound opt.1 t) (Nat.add_le_add_left (toll _ _) _)⟩

theorem free (s : State) (js : List Job) : terminal s js none = value s js := by
  have := terminalRange s js none
  rw [credit] at this
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
