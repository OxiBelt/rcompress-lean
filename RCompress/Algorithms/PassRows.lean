import RCompress.Cost.PassExact

namespace RCompress.Deflate.Screen.Residual.Rows

def count := 116
abbrev Row := Fin count

/-- Remove the seven duplicate phase columns of each full row. -/
def compress (i : Nat) :=
  if i < 16 then i else if i < 376 then 16+(i-16)/8
  else if i < 386 then 61+(i-376) else 71+(i-386)/8

def expand (i : Nat) :=
  if i < 16 then i else if i < 61 then 16+8*(i-16)
  else if i < 71 then 376+(i-61) else 386+8*(i-71)

def state (i : Nat) := representativeAt (expand i)
def cell (s : Meter) := compress (index (classOf s))

def valid (i : Nat) := decide (Form (state i) ∧ cell (state i) = i)
def returns (s : Meter) := decide (cell s < count ∧ classOf (state (cell s)) = classOf s)

theorem reachTable : (List.range count).all valid = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem collapse : (List.range size).all (fun i => returns (representativeAt i)) = true :=
  by decide +kernel

theorem reach (r : Row) : Form (state r.val) ∧ cell (state r.val) = r.val :=
  of_decide_eq_true (List.all_eq_true.mp reachTable r.val (List.mem_range.mpr r.isLt))

variable {s t : Meter}

theorem cover (ok : Form s) : cell s < count ∧ classOf (state (cell s)) = classOf s := by
  obtain ⟨lo,eq⟩ := covered ok
  have x := List.all_eq_true.mp collapse _ (List.mem_range.mpr lo)
  unfold returns at x
  have cl : classOf (representativeAt (number s)) = classOf s := congrArg Key.erase eq
  have c : cell (representativeAt (number s)) = cell s := by rw [cell,cl];rfl
  rw [c,cl] at x
  exact of_decide_eq_true x

def label (s : Meter) (ok : Form s) : Row := ⟨cell s,(cover ok).1⟩
def view (i : Row) := state i.val

theorem criterion (a : Form s) (b : Form t) : cell s = cell t ↔ CountEq s t := by
  rw [necessary a b]
  constructor
  · intro eq
    have h := (cover a).2
    rw [eq,(cover b).2] at h
    exact h.symm
  · intro eq;rw [cell,cell,eq]

theorem represented (ok : Form s) : CountEq (view (label s ok)) s :=
  countOK (reach _).1 ok (cover ok).2

end RCompress.Deflate.Screen.Residual.Rows
