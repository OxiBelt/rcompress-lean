import RCompress.Algorithms.Seeds.BorrowedResult

namespace RCompress.LZ.Seed

variable {s : Tape} {h : Bytes} {p : Limits} {e : Tape.Engine}
  {r : Ring} {w : Nat}

theorem retainedEq (ok : r.Growing w h) : r.retained = retain w h := by
  rw [ok.1.retained,retain,retain,show h.length - min w h.length = h.length-w by omega]

def startTape (r : Ring) : Tape := ⟨r,#[]⟩

theorem beginOK (ok : r.Growing w h) : (startTape r).Staged w h h :=
  ⟨ok,by simp [startTape]⟩

theorem keep (ok : r.Growing w h) (x : Bytes) :
    (((startTape r).append x).drain w).base.Growing w (h++x) ∧
    (((startTape r).append x).drain w).base.retained = retain w (h++x) ∧
    (((startTape r).append x).drain w).base.cells.size = min w (h.length+x.length) := by
  have live := ((beginOK ok).append x).drain
  refine ⟨live.1,retainedEq live.1,?_⟩
  rw [live.size.1,List.length_append]

/-- A fixed-capacity release is unsafe when the base has no spare cells. -/
theorem lost (w : Nat) (positive : 0 < w) :
    ∃ t : Tape, t.Staged w [] [37] ∧ t.release.base.retained = [] ∧
      (t.drain w).base.retained = [37] := by
  let t := (compact w #[]).add 37
  have ok : t.Staged w [] [37] := (staged w #[]).add 37
  refine ⟨t,ok,?_,?_⟩
  · simp [t,Tape.add,compact,Ring.wrap,Tape.release,Ring.commit,Ring.retained,extent]
  · rw [retainedEq ok.drain.1,retain]
    simp [Nat.sub_eq_zero_of_le positive]

end RCompress.LZ.Seed
