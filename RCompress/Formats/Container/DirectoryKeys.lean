import RCompress.Formats.Container.DirectoryBuffers
import RCompress.Formats.Container.DirectoryCredit

namespace RCompress.Container.Stream.Match

/-- At most one side is pending. During directory parsing, old rows are in
comparison order and newly retained promises are in reverse order. -/
inductive Carry where
  | pending (first : Entry) (rest : List Entry)
  | future (rev : List Entry)
  deriving Repr, BEq, DecidableEq

def start : List Entry → Carry
  | [] => .future []
  | e::es => .pending e es

def beginAt : Debt → Option Carry
  | .prior rev => some (start rev.reverse)
  | _ => none

def push : Carry → Entry → Option Carry
  | .pending first rest,e => if first = e then some (start rest) else none
  | .future rev,e => some (.future (e::rev))

def close : Carry → Option (List Entry)
  | .pending .. => none
  | .future rev => some rev.reverse

def finish (ptr repeated : Nat) (q : Carry) : Option Debt :=
  (close q).map (Debt.due ptr repeated)

def announce (q : Debt) (ptr : Nat) (d : Directory) : Option Debt := do
  let a ← beginAt q
  let b ← d.entries.foldlM push a
  finish ptr d.repeated b

def alive : Debt → Option Debt
  | .mismatch => none
  | q => some q

theorem later (rev rows : List Entry) :
    rows.foldlM push (.future rev) = some (.future (rows.reverse++rev)) := by
  induction rows generalizing rev with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldlM_cons,push,Option.bind_eq_bind,Option.bind_some,ih]
    simp

theorem exact (prior rows : List Entry) :
    (rows.foldlM push (start prior)).bind close = removeFront prior rows := by
  induction prior generalizing rows with
  | nil => rw [start,later];simp [close,removeFront]
  | cons e es ih =>
    cases rows with
    | nil => rfl
    | cons a rows =>
      rw [List.foldlM_cons,start,push,removeFront]
      split
      · exact ih rows
      · rfl

theorem matches_debt (q : Debt) (ptr : Nat) (d : Directory) :
    announce q ptr d = alive (q.announce ptr d) := by
  cases q with
  | mismatch | due => rfl
  | prior rev =>
    rw [Debt.announce,announce,beginAt,Option.bind_eq_bind,Option.bind_some]
    rw [← exact]
    cases next : d.entries.foldlM push (start rev.reverse) with
    | none => rfl
    | some y => cases y <;> rfl

end RCompress.Container.Stream.Match

namespace RCompress.Container.Stream.Match

variable {prior rows : List Entry}

theorem future {rev : List Entry} :
    rows.foldlM push (start prior) = some (.future rev) ↔ rows = prior ++ rev.reverse := by
  constructor
  · intro hit
    have h := exact prior rows
    rw [hit,Option.bind_some,close] at h
    exact removeFront_iff.mp h.symm
  · intro eq
    have h := exact prior rows
    rw [removeFront_iff.mpr eq] at h
    obtain ⟨x,hit,same⟩ := Option.bind_eq_some_iff.mp h
    cases x with
    | pending => contradiction
    | future r =>
      rw [close] at same
      rw [List.reverse_inj.mp (Option.some.inj same)] at hit
      exact hit

theorem pending {x : Entry} {xs : List Entry} :
    rows.foldlM push (start prior) = some (.pending x xs) ↔ prior = rows ++ x::xs := by
  induction rows generalizing prior with
  | nil => cases prior <;> simp [start]
  | cons a rows ih =>
    cases prior with
    | nil =>
      rw [start,later]
      simp
    | cons y ys =>
      rw [List.foldlM_cons,start,push]
      split
      next eq => subst y;simpa using ih (prior := ys)
      next ne => simp [ne]

def Compatible (a b : List Entry) :=
  (∃ extra, a = b++extra) ∨ (∃ extra, b = a++extra)

theorem crossed :
    (rows.foldlM push (start prior)).isSome ↔ Compatible prior rows := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨x,hit⟩
    cases x with
    | future => exact .inr ⟨_,future.mp hit⟩
    | pending => exact .inl ⟨_,pending.mp hit⟩
  · rintro (⟨_|⟨a,v⟩,eq⟩|⟨w,eq⟩)
    · exact ⟨.future [],future.mpr (by simpa using eq.symm)⟩
    · exact ⟨_,pending.mpr eq⟩
    · exact ⟨.future w.reverse,future.mpr (by simp [eq])⟩

theorem irreversible (no : rows.foldlM push (start prior) = none) (tail : List Entry) :
    (rows++tail).foldlM push (start prior) = none := by
  rw [List.foldlM_append,no];rfl

end RCompress.Container.Stream.Match

namespace RCompress.Container.Stream.Match
open Debt.Budget

def live : Carry → List Entry
  | .pending x xs => x::xs
  | .future rev => rev

def resident (w : Weight) (q : Carry) := weight w (live q)

def peak (w : Weight) (q : Carry) : List Entry → Nat
  | [] => resident w q
  | x::xs =>
    match push q x with
    | none => resident w q
    | some u => max (resident w q) (peak w u xs)

theorem collecting (w : Weight) (rev rows : List Entry) :
    peak w (.future rev) rows = weight w rev + weight w rows := by
  induction rows generalizing rev with
  | nil => simp [peak,resident,live,weight]
  | cons a rows ih =>
    simp only [peak,push,ih,resident,live,weight,List.map_cons,List.sum_cons]
    omega

theorem aligned (w : Weight) (prior rest : List Entry) :
    peak w (start prior) (prior++rest) = max (weight w prior) (weight w rest) := by
  induction prior with
  | nil => simp [start,collecting,weight]
  | cons e prior ih =>
    rw [List.cons_append,start,peak,push,ite_eq_left rfl]
    simp only [ih,resident,live,weight,List.map_cons,List.sum_cons]
    omega

theorem bounded (w : Weight) (prior rows : List Entry) :
    peak w (start prior) rows ≤ max (weight w prior) (weight w rows) := by
  induction prior generalizing rows with
  | nil => simp [start,collecting,weight]
  | cons e prior ih =>
    cases rows with
    | nil => exact Nat.le_max_left _ _
    | cons x rows =>
      rw [start,peak,push]
      by_cases eq : e = x
      · rw [ite_eq_left eq]
        subst x
        have h := ih rows
        simp only [resident,live,weight,List.map_cons,List.sum_cons] at h ⊢
        omega
      · rw [ite_eq_right eq];exact Nat.le_max_left _ _

end RCompress.Container.Stream.Match
