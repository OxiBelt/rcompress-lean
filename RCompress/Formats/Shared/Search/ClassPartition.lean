import RCompress.Formats.Shared.Search.OperationClass

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

abbrev Row := Parameter × Nat
structure Job where
  shape : Class
  rows : List Row
  deriving Repr, DecidableEq

def put (c : Class) (r : Row) : List Job → List Job
  | [] => [⟨c,[r]⟩]
  | j :: js => if j.shape = c then {j with rows := r::j.rows}::js else j :: put c r js

def jobs (ts : Array Transform) :=
  ts.toList.zipIdx.foldr (fun (t,i) js =>
    let (c,p) := classify t
    put c (p,i) js) []

def HasRow (js : List Job) (c : Class) (r : Row) :=
  ∃ j ∈ js, j.shape = c ∧ r ∈ j.rows

theorem pushRow (c d : Class) (r s : Row) (js : List Job) :
    HasRow (put c r js) d s ↔ (d = c ∧ s = r) ∨ HasRow js d s := by
  induction js with
  | nil => simp [put,HasRow,eq_comm (a := c)]
  | cons j js ih =>
    have cons (y : Job) (ys : List Job) :
        HasRow (y::ys) d s ↔ (y.shape = d ∧ s ∈ y.rows) ∨ HasRow ys d s := by
      simp [HasRow]
    rw [put]
    split
    next eq => rw [cons,cons];simp only [List.mem_cons];grind only
    next => rw [cons,cons,ih];exact or_left_comm

theorem partition (ts : Array Transform) (c : Class) (p : Parameter) (i : Nat) :
    HasRow (jobs ts) c (p,i) ↔ ∃ t, ts[i]? = some t ∧ classify t = (c,p) := by
  suffices ∀ ps : List (Transform × Nat),
      HasRow (ps.foldr (fun (t,r) js => put (classify t).1 ((classify t).2,r) js) []) c (p,i)
        ↔ ∃ t, (t,i) ∈ ps ∧ classify t = (c,p) by
    simpa only [jobs,List.mem_zipIdx_iff_getElem?,Array.getElem?_toList] using this ts.toList.zipIdx
  intro ps
  induction ps with
  | nil => simp [HasRow]
  | cons x xs ih =>
    obtain ⟨t,r⟩ := x
    simp only [List.foldr_cons,pushRow,ih,List.mem_cons,Prod.mk.injEq]
    cases e : classify t with
    | mk d q =>
      simp only [or_and_right,exists_or,and_assoc,exists_eq_left,e,Prod.mk.injEq]
      grind only

def rowCount (js : List Job) := (js.map (fun j => j.rows.length)).sum

theorem pricePush (c : Class) (r : Row) (js : List Job) :
    rowCount (put c r js) = rowCount js+1 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    unfold rowCount at *
    rw [put];split <;> simp only [List.map_cons,List.sum_cons,List.length_cons] <;> omega

theorem count (ts : Array Transform) : rowCount (jobs ts) = ts.size := by
  have h (ps : List (Transform × Nat)) :
      rowCount (ps.foldr (fun (t,r) js => put (classify t).1 ((classify t).2,r) js) [])
        = ps.length := by
    induction ps with
    | nil => rfl
    | cons e xs ih => simp [pricePush,ih]
  simpa only [jobs,List.length_zipIdx,Array.length_toList] using h ts.toList.zipIdx

theorem shapes (js : List Job) (c d : Class) (r : Row) :
    d ∈ (put c r js).map Job.shape ↔ d = c ∨ d ∈ js.map Job.shape := by
  induction js with
  | nil => simp [put]
  | cons j js ih =>
    rw [put];split
    next eq => simp [eq]
    next => simp [ih,or_left_comm]

theorem unique (ts : Array Transform) : ((jobs ts).map Job.shape).Nodup := by
  have step (js : List Job) (c : Class) (r : Row) :
      ((put c r js).map Job.shape).Nodup ↔ (js.map Job.shape).Nodup := by
    induction js with
    | nil => simp [put]
    | cons j js ih =>
      rw [put];split
      · rfl
      next ne => rw [List.map_cons,List.nodup_cons,ih,List.map_cons,List.nodup_cons,shapes,or_iff_right ne]
  unfold jobs
  generalize ts.toList.zipIdx = xs
  induction xs with
  | nil => exact .nil
  | cons e xs ih => rw [List.foldr_cons];exact (step _ _ _).mpr ih

end RCompress.Shared.Search
