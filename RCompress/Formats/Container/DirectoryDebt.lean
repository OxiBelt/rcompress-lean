import RCompress.Formats.Container.FooterCarry

namespace RCompress

variable {α : Type} [DecidableEq α]

/-- Remove exactly the requested prefix, failing on mismatch
    or an early end of the advertised sequence. -/
def removeFront : List α → List α → Option (List α)
  | [], xs => some xs
  | _::_, [] => none
  | a::as, b::bs => if a = b then removeFront as bs else none

theorem removeFront_iff {a b r : List α} :
    removeFront a b = some r ↔ b = a++r := by
  induction a generalizing b with
  | nil => simp [removeFront]
  | cons x xs ih =>
    cases b with
    | nil => simp [removeFront]
    | cons y ys =>
      by_cases h : x = y
      · subst y;simp [removeFront,ih]
      · simp [removeFront,h,Ne.symm h]

theorem removeFront_append (a b xs : List α) :
    removeFront (a++b) xs = (removeFront a xs).bind (removeFront b) := by
  induction a generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    cases xs with
    | nil => rfl
    | cons z zs =>
      by_cases h : y = z <;> simp [removeFront,h,ih]

end RCompress

namespace RCompress.Container.Stream

/-- Prior content headers, or outstanding advertised rows after the
    directory, or a discrepancy that no later chunk can repair. -/
inductive Debt where
  | prior (rev : List Entry)
  | due (pointer repeated : Nat) (rows : List Entry)
  | mismatch
  deriving Repr, BEq, DecidableEq

namespace Debt

def reconcile (p r : Nat) (rows : Option (List Entry)) :=
  match rows with
  | none => mismatch
  | some xs => due p r xs

def observe (q : Debt) (e : Entry) : Debt :=
  match q with
  | prior rev => prior (e::rev)
  | due p r rows => reconcile p r (removeFront [e] rows)
  | mismatch => mismatch

def announce (q : Debt) (i : Nat) (d : Directory) : Debt :=
  match q with
  | prior rev => reconcile i d.repeated (removeFront rev.reverse d.entries)
  | _ => mismatch

def step (q : Debt) (a : Located) : Debt :=
  match a.entry with
  | some e => observe q e
  | none => match a.directory with
    | some (i,d) => announce q i d
    | none => q

def check (q : Debt) (echo : Option Nat) : Option Nat :=
  match q with
  | prior _ => if echo.isNone then some 0 else none
  | due p r [] => if r = echo.getD 0 then some p else none
  | _ => none

def compareAll (rows : List Entry) : List (Nat × Directory) → Debt
  | [] => prior rows.reverse
  | [(i,d)] => reconcile i d.repeated (removeFront rows d.entries)
  | _ => mismatch

def summary (cs : List Located) :=
  compareAll (cs.filterMap Located.entry) (cs.filterMap Located.directory)

def start := prior []

end Debt
end RCompress.Container.Stream

namespace RCompress.Container.Stream.Debt

theorem separate {x : Located} {a : Entry} (hit : x.entry = some a) : x.directory = none := by
  unfold Located.directory
  unfold Located.entry at hit
  cases h : x.chunk.value <;> rw [h] at hit <;> first | rfl | contradiction

theorem incoming (rows : List Entry) (ds : List (Nat × Directory)) (e : Entry) :
    observe (compareAll rows ds) e = compareAll (rows++[e]) ds := by
  rcases ds with _|⟨⟨i,d⟩,_|⟨y,ys⟩⟩
  · simp [compareAll,observe]
  · rw [compareAll,compareAll,removeFront_append]
    cases removeFront rows d.entries <;> rfl
  · rfl

theorem first (rows : List Entry) (ds : List (Nat × Directory)) (i : Nat) (d : Directory) :
    announce (compareAll rows ds) i d = compareAll rows (ds++[(i,d)]) := by
  rcases ds with _|⟨⟨pos,old⟩,_|⟨y,ys⟩⟩
  · simp [compareAll,announce]
  · rw [compareAll]
    cases removeFront rows old.entries <;> rfl
  · rfl

theorem snoc (cs : List Located) (x : Located) : step (summary cs) x = summary (cs++[x]) := by
  rw [step,summary,summary,List.filterMap_append,List.filterMap_append]
  cases h : x.entry with
  | some e =>
    simp [h,separate h,incoming]
  | none =>
    cases a : x.directory with
    | none => simp [h,a]
    | some pair =>
      obtain ⟨i,d⟩ := pair
      simp [h,a,first]

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt

theorem fold (xs : List Located) : xs.foldl step start = summary xs :=
  online step summary snoc [] xs

theorem shared (rows : List Entry) (i : Nat) (d : Directory) (echo : Option Nat) :
    (compareAll rows [(i,d)]).check echo =
      if d = ⟨echo.getD 0,rows⟩ then some i else none := by
  by_cases eq : d.entries = rows
  · have full : removeFront rows d.entries = some [] :=
      removeFront_iff.mpr (by simpa)
    obtain ⟨r,ys⟩ := d
    dsimp only at eq
    subst ys
    simp [compareAll,full,reconcile,check]
  have diff : d ≠ ⟨echo.getD 0,rows⟩ := by
    intro e
    exact eq (congrArg Directory.entries e)
  have no : removeFront rows d.entries ≠ some [] := by
    rw [Ne,removeFront_iff,List.append_nil];exact eq
  rw [ite_eq_right diff,compareAll]
  cases h : removeFront rows d.entries with
  | none => rfl
  | some xs => cases xs with
    | nil => contradiction
    | cons => rfl

theorem check_eq (cs : List Located) :
    (summary cs).check (cs.findSome? Located.echo) = checkDirectory cs := by
  rw [summary,checkDirectory]
  rcases h : cs.filterMap Located.directory with _|⟨⟨p,d⟩,_|⟨q,qs⟩⟩
  · rfl
  · exact shared _ _ _ _
  · rfl

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt

variable {cs : List Located} {p : Nat}

theorem exact : (cs.foldl step start).check (cs.findSome? Located.echo) = some p ↔
    DirectoryAt cs p := by
  rw [fold,check_eq,directory_iff]

theorem due_iff {rows : List Entry} {r : Nat} :
    summary cs = due p r rows ↔ ∃ d, cs.filterMap Located.directory = [(p,d)] ∧
      d.repeated = r ∧ d.entries = cs.filterMap Located.entry ++ rows := by
  rw [summary]
  constructor
  · intro ok
    rcases h : cs.filterMap Located.directory with _|⟨⟨i,d⟩,_|⟨x,xs⟩⟩ <;>
      rw [h] at ok
    · contradiction
    · rw [compareAll] at ok
      cases a : removeFront (cs.filterMap Located.entry) d.entries with
      | none => rw [a] at ok;contradiction
      | some rest =>
        rw [a] at ok
        cases ok
        exact ⟨d,rfl,rfl,removeFront_iff.mp a⟩
    · contradiction
  · rintro ⟨d,h,rfl,eq⟩
    rw [h,compareAll,removeFront_iff.mpr eq];rfl

theorem prior_iff {rev : List Entry} :
    summary cs = prior rev ↔ cs.filterMap Located.directory = [] ∧
      (cs.filterMap Located.entry).reverse = rev := by
  rw [summary]
  rcases h : cs.filterMap Located.directory with _|⟨⟨i,d⟩,_|⟨x,xs⟩⟩
  · simp [compareAll]
  · rw [compareAll]
    cases removeFront (cs.filterMap Located.entry) d.entries <;> simp [reconcile]
  · simp [compareAll]

end RCompress.Container.Stream.Debt

namespace RCompress.Container.Stream.Debt.Trials
open Experiments.Box

def pieces (n : Nat) : List Piece := (List.range n).map fun i =>
  data .whole (List.replicate (i%11) (UInt8.ofNat i))

def withDir (ps : List Piece) (k : Nat) (d : Directory) :=
  ps.take k ++ [.directory d] ++ ps.drop k

def entries (ps : List Piece) := locate 5 (ps.map Chunk.make)

/-- Finite vector generator. The test independently checks every
    proposed directory against the final encoded addresses. -/
def makeDir (ps : List Piece) (k : Nat) : Nat → Directory
  | 0 => expected (entries ps)
  | fuel+1 => expected (entries (withDir ps k (makeDir ps k fuel)))

def alter (d : Directory) (i : Nat) (header : Bool) : Directory :=
  {d with entries := d.entries.modify i (fun a =>
    if header then {a with head := a.head ++ [0]} else {a with ptr := a.ptr+1})}

def variations (d : Directory) : List Directory :=
  [{d with repeated := d.repeated+1},{d with entries := d.entries.dropLast},
   {d with entries := d.entries++[⟨0,[]⟩]}] ++
     (List.range d.entries.length).flatMap (fun i => [alter d i true,alter d i false])

def results (cs : List Located) :=
  ((cs.foldl step start).check (cs.findSome? Located.echo),checkDirectory cs)

end RCompress.Container.Stream.Debt.Trials
