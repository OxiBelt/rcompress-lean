import RCompress.Cost.KnownSeparation

namespace RCompress.Deflate.Screen.Residual.Known

/-- Retain five consecutive portions of the all-phase numbering.
    The remaining labels go through the terminal classification. -/
def compact (i : Nat) :=
  if i < 168 then i-7 else if i < 240 then i-15 else if i < 304 then i-31
  else if i < 352 then i-55 else i-79

def expand (j : Nat) :=
  if j < 161 then j+7 else if j < 225 then j+15 else if j < 273 then j+31
  else if j < 297 then j+55 else j+79

def full := 587

def fits (i : Nat) := if strong (representativeAt i)
  then decide (compact i < full ∧ expand (compact i) = i) else true

set_option maxRecDepth 4096 in
theorem rows : (List.range size).all fits := by decide +kernel

set_option maxRecDepth 4096 in
theorem kept : (List.range full).all fun j =>
    decide (expand j < size ∧ strong (representativeAt (expand j)) ∧ compact (expand j) = j) :=
  by decide +kernel

variable {s t : Meter} {p : Nat}

theorem active (ok : Form s) (on : strong s) :
    compact (number s) < full ∧ expand (compact (number s)) = number s ∧
    key (representativeAt (expand (compact (number s)))) = key s := by
  obtain ⟨le,eq⟩ := covered ok
  have other := (slot le).1
  have go := (expose ok other (p := 0) (fun ts => sound ok other eq.symm ts 0) on).1
  have use := List.all_eq_true.mp rows _ (List.mem_range.mpr le)
  rw [fits,ite_eq_left go] at use
  obtain ⟨bound,round⟩ := of_decide_eq_true use
  exact ⟨bound,round,by rw [round,eq]⟩

def numberAt (s : Meter) (p : Nat) :=
  if strong s then compact (number s) else full+(stop s p).rank

def width := 609

theorem labelBound (ok : Form s) (p : Nat) : numberAt s p < width := by
  rw [numberAt];split
  next live =>
    have := (active ok live).1;unfold width;unfold full at this;omega
  next rest =>
    have := (ranked ok rest p).1;unfold width full;omega

theorem exactPhase (a : Form s) (b : Form t) :
    Same p s t ↔ numberAt s p = numberAt t p := by
  by_cases on : strong s
  · rw [numberAt,ite_eq_left on,numberAt]
    constructor
    · intro eq
      obtain ⟨live,shape⟩ := expose a b eq on
      rw [ite_eq_left live,number,number,shape]
    · intro eq
      split at eq
      next live =>
        have identity := congrArg expand eq
        rw [(active a on).2.1,(active b live).2.1] at identity
        exact fun ts => (sameIndex a b).mp identity ts p
      next =>
        have := (active a on).1
        omega
  by_cases live : strong t
  · have cap := (active b live).1
    rw [numberAt,ite_eq_right on,numberAt,ite_eq_left live]
    exact ⟨fun h => False.elim (on (expose b a h.symm live).1),fun eq => by omega⟩
  rw [numberAt,ite_eq_right on,numberAt,ite_eq_right live,Nat.add_left_cancel_iff,
    separated a b on live]

end RCompress.Deflate.Screen.Residual.Known
