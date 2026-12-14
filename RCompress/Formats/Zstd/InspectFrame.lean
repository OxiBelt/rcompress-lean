import RCompress.Formats.Zstd.InspectChain
import RCompress.Formats.Zstd.RingDecode

namespace RCompress.Zstd.Inspect

/-- Checked frames go through the byte evaluator. A present checksum
    is never silently discarded. -/
def single (step : Step) (p : Policy) (k : Nat) : Frame → Option Nat
  | .skip .. => some 0
  | .standard h bs cs => do
    if h.checksum then
      (SplitReplay.single p k (.standard h bs cs)).map List.length
    else if h.window ≤ p.maxWindow ∧ cs = none then
      let d ← chooseDictionary p h.dictionary
      let x ← scanWith step d.tracks 0 bs
      if x.need.fits (context p h d) ∧ x.count ≤ k ∧ lengthOK h.content x.count then
        some x.count
      else none
    else none

variable {p : Policy} {f : Frame} {k n : Nat}

theorem single_iff :
    single one p k f = some n ↔ ∃ out, FrameOutput p f out ∧ out.length ≤ k ∧ out.length = n := by
  cases f with
  | skip tag payload =>
    constructor
    · intro e; cases e; exact ⟨_,.skip ..,Nat.zero_le _,rfl⟩
    · rintro ⟨out,ok,_,rfl⟩; cases ok; rfl
  | standard h bs cs =>
    rw [single]
    split
    next =>
      simp only [SplitReplay.single_eq,Option.map_eq_some_iff,frame_exact p _ _ _, and_assoc]
    next flag =>
      have absent : h.checksum = false := Bool.eq_false_iff.mpr flag
      constructor
      · intro e
        split at e
        next gate =>
          obtain ⟨d,dict,body⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨x,got,last⟩ := Option.bind_eq_some_iff.mp body
          split at last
          next ok =>
            cases last
            rw [show scanWith one = analyze from scan_eq] at got
            obtain ⟨xs,run,sz⟩ := blocks_exist (h := []) got ok.1
            exact ⟨xs,.standard gate.1 dict run (by rw [sz]; exact ok.2.2)
              (.inl ⟨absent,gate.2⟩),by rw [sz]; exact ok.2.1,sz⟩
          next => contradiction
        next => contradiction
      · rintro ⟨out,sem,le,rfl⟩
        cases sem with
        | standard win dict result len check =>
          have clear : cs = none := by
            rcases check with a | b
            · exact a.2
            · exact False.elim (flag b.1)
          obtain ⟨x,got,ok,count,_⟩ := of_blocks result
          simp only [List.length_nil] at got
          simp [win,clear,dict,show scanWith one = analyze from scan_eq,got,ok,count,le,len]

theorem single_eq (p : Policy) (k : Nat) (f : Frame) :
    single one p k f = (decodeFrame p k f).map List.length := by
  apply Option.ext
  intro n
  simp only [single_iff,Option.map_eq_some_iff,frame_exact p _ _ _,and_assoc]

end RCompress.Zstd.Inspect
