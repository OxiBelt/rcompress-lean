import RCompress.Algorithms.Seeds.BorrowedLanes

namespace RCompress.LZ.Seed

/-- Certification for an initially partial base. The policy window may
    exceed physical capacity, and local output supplies the difference. -/
def Capable (e : Tape.Engine) : Prop :=
  ∀ {s : Tape} {w d : Nat} {prior h : Bytes}, s.Staged w prior h →
    0 < d → d ≤ w → d ≤ s.available → ∀ n, e.run s d n = s.append (scalar h d n)

theorem splitOK : Capable Tape.splitEngine := fun ok _ _ fits n => ok.replay fits n

theorem serialOK : Capable Tape.serialEngine := by
  intro s w d prior h ok _ _ fits n
  change s.serial d n = _
  rw [← Tape.switch]
  exact ok.replay fits n

theorem vectorOK (width : Nat) : Capable (Tape.vectorEngine width) :=
  fun ok pos _ fits n => lanes ok pos fits n width

/-- An engine that meets the full-capacity contract can still be
    wrong on compact states. -/
def physicalOnly : Tape.Engine where
  run s d n := if d ≤ s.base.cells.size then s.copy d n else s
  sound := by
    intro s w h d ok pos small le n
    rw [ite_eq_left (by rw [ok.space.1];exact small)]
    exact Tape.encoded ok small le n

theorem strict : ¬ Capable physicalOnly := by
  intro universal
  have ok := (staged 1 #[]).add 37
  have bad := universal ok (d := 1) (by decide) (by decide) (by decide) 3
  have len := congrArg (fun x => x.out.size) bad
  revert len
  decide

end RCompress.LZ.Seed
