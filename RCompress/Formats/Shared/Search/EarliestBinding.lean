import RCompress.Formats.Shared.Search.LengthPlan

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

structure Shelf where
  size : Nat
  ask : Bytes → Option Nat

def first (out : Bytes) : List Shelf → Option Nat
  | [] => none
  | q::qs =>
    match q.ask out with
    | some k => some k
    | none => (first out qs).map (q.size+·)

def Shelf.Sound (q : Shelf) (d : Dictionary) (n : Nat) :=
  q.size = d.capacity n ∧ ∀ out, Minimum (q.ask out) (fun i => d.Ref n i out)

theorem staticCons {n i : Nat} {d : Dictionary} {ds : List Dictionary} {out : Bytes} :
    Static n (d::ds) i out ↔ d.Ref n i out ∨
      ∃ j, Static n ds j out ∧ d.capacity n+j = i := by
  constructor
  · intro h
    cases h with
    | first ref => exact .inl ref
    | later le tail => exact .inr ⟨_,tail,Nat.add_sub_of_le le⟩
  · rintro (hit|⟨j,tail,rfl⟩)
    · exact .first hit
    · exact .later (Nat.le_add_right ..) (by simpa using tail)

theorem extend {n : Nat} {d : Dictionary} {ds : List Dictionary} (out : Bytes)
    {q : Shelf} {qs : List Shelf} (own : q.Sound d n)
    (next : Minimum (first out qs) (fun i => Static n ds i out)) :
    Minimum (first out (q::qs)) (fun i => Static n (d::ds) i out) := by
  intro k
  rw [first]
  cases e : q.ask out with
  | none =>
    have impossible := (own.2 out).absent.mp e
    have h := lift (k := k) next (d.capacity n+·) (fun i j le => Nat.add_le_add_left le _)
    rw [own.1]
    refine h.trans ?_
    constructor
    · rintro ⟨j,hj,le⟩
      exact ⟨_,staticCons.mpr (.inr ⟨j,hj,rfl⟩),le⟩
    · rintro ⟨i,h,le⟩
      rcases staticCons.mp h with ref|⟨j,hit,rfl⟩
      · exact (impossible ⟨_,ref⟩).elim
      · exact ⟨_,hit,le⟩
  | some i =>
    obtain ⟨hit,minimal⟩ := (own.2 out).exact e
    rw [yes]
    constructor
    · intro le
      exact ⟨i,.first hit,le⟩
    · rintro ⟨j,occurs,le⟩
      rcases staticCons.mp occurs with ref|⟨k,_,rfl⟩
      · exact Nat.le_trans (minimal j ref) le
      · have upper := Dictionary.available.mp ⟨_,hit⟩
        omega

theorem firstSpec {n : Nat} {ds : List Dictionary} (make : Dictionary → Shelf)
    (ok : ∀ d ∈ ds, (make d).Sound d n) (out : Bytes) :
    Minimum (first out (ds.map make)) (fun i => Static n ds i out) := by
  induction ds with
  | nil =>
    intro k
    exact iff_of_false no (fun ⟨_,h,_⟩ => by cases h)
  | cons d ds ih =>
    rw [List.map_cons]
    exact extend out (ok _ List.mem_cons_self)
      (ih (fun e mem => ok _ (List.mem_cons_of_mem _ mem)))

end Length

end RCompress.Shared.Search
