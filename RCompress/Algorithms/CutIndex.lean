import RCompress.Algorithms.RetentionScan

namespace RCompress.Retention.Cut
variable {S V : Type}

structure Index (S V : Type) where
  cells : List (Cell S V)
  floor : Nat
  cached : Quote S V
  visits : Nat

def Index.Valid (t : Index S V) (shared : S) (rs : List (Row S V)) :=
  t.cells.map Cell.row = build rs ∧ Sound t.cells ∧
    (∀ s, t.floor ≤ (solve rs s).cost) ∧ t.cached = solve rs shared

variable [DecidableEq S] {t : Index S V} {shared : S} {rs : List (Row S V)}

def lookup (t : Index S V) (shared s : S) (c : Ceiling) :=
  if s = shared then (⟨trim c t.cached,0⟩ : Reply S V)
  else scan t.cells s c

theorem lookup_eq (h : t.Valid shared rs) (s : S) (c : Ceiling) :
    (lookup t shared s c).value = trim c (solve rs s) := by
  rw [lookup]
  split
  next same => rw [same,h.2.2.2]
  next => rw [exact h.2.1,h.1];rfl

theorem lookup_limit (t : Index S V) (shared s : S) (c : Ceiling) :
    (lookup t shared s c).visits ≤ t.cells.length := by
  rw [lookup]
  split
  · exact Nat.zero_le _
  · exact visits_le ..

/-- Consider the current action before all later entries in menu order.
    The later ones have already been evaluated. A tie goes to this one. -/
def tryEntry (t : Index S V) (shared : S) (a : Action S V) (inc : Option (Quote S V)) :
    Reply S V :=
  let bound := inc.map Quote.cost
  let pay := a.item.fee
  if allowed bound (pay+t.floor) then
    let more := lookup t shared a.state (rest bound pay)
    ⟨match more.value with
      | none => inc
      | some q => some (q.change a),more.visits⟩
  else ⟨inc,0⟩

theorem entry_eq (h : t.Valid shared rs) (a : Action S V) (inc : Option (Quote S V)) :
    let now := (solve rs a.state).change a
    (tryEntry t shared a inc).value = some (inc.elim now (minOn Quote.cost now)) := by
  dsimp only
  rw [tryEntry]
  have low := h.2.2.1 a.state
  split
  next pass =>
    have one := smaller (Nat.le_add_right ..) pass
    dsimp only
    rw [lookup_eq h,trim]
    simp only [tail one]
    cases inc with
    | none => simp [allowed]
    | some q =>
      by_cases fit : a.item.fee + (solve rs a.state).cost ≤ q.cost <;>
        simp [allowed,minOn,Quote.change,fit]
  next skip =>
    cases inc with
    | none => contradiction
    | some q =>
      simp [allowed] at skip
      have loss : ¬a.item.fee + (solve rs a.state).cost ≤ q.cost := by omega
      simp [minOn,Quote.change,loss]

theorem entry_limit (t : Index S V) (shared : S) (a : Action S V) (inc : Option (Quote S V)) :
    (tryEntry t shared a inc).visits ≤ t.cells.length := by
  rw [tryEntry];split
  · exact lookup_limit ..
  · exact Nat.zero_le _

def search (t : Index S V) (shared : S) : List (Action S V) → Reply S V
  | [] => ⟨none,0⟩
  | a::as =>
    let later := search t shared as
    let here := tryEntry t shared a later.value
    ⟨here.value,here.visits + later.visits⟩

theorem search_eq (h : t.Valid shared rs) (menu : List (Action S V)) :
    (search t shared menu).value =
      (menu.map fun a => (solve rs a.state).change a).minOn? Quote.cost := by
  induction menu with
  | nil => rfl
  | cons a as ih =>
    rw [search,List.map_cons,List.minOn?_cons]
    dsimp only
    rw [ih,entry_eq h]

theorem search_limit (t : Index S V) (shared : S) (menu : List (Action S V)) :
    (search t shared menu).visits ≤ menu.length*t.cells.length := by
  induction menu with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [search,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (entry_limit ..)

end RCompress.Retention.Cut
