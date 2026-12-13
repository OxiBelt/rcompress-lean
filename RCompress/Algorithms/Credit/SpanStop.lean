import RCompress.Algorithms.Credit.SpanCapsule

namespace RCompress.LZ.Credit
open Std

def plan (w : Nat) : List Token → Nat → TreeSet Nat → TreeSet Nat
  | [], _, s => s
  | t::ts, b,s =>
    if w ≤ b then s else plan w ts (b+t.size) (s.insertMany (region b t))

def effort (w : Nat) : List Token → Nat → Nat × Nat
  | [], _ => (0,0)
  | t::ts, b =>
    if w ≤ b then (0,0)
    else
      let later := effort w ts (b+t.size)
      (1+later.1,(region b t).length+later.2)

variable {p : Limits} {h x : Bytes} {ts : List Token}

theorem portion {t : Token} (ok : Step p h t x) (b : Nat) :
    (region b t).length ≤ min t.size (p.window-b) := by
  refine Nat.le_min.mpr ⟨region_length ..,?_⟩
  cases t with
  | lit => simp [region]
  | copy d n =>
    have h := ok.1.1
    rw [region,List.length_range'];omega

theorem expired (ok : Expands p h ts x) (b : Nat) (late : p.window ≤ b) (s : TreeSet Nat) :
    (ts.foldl mark (b,s)).2 = s := by
  induction ok generalizing b s with
  | nil => rfl
  | @cons h t ts a z step more ih =>
    have bound := portion step b
    have none : region b t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [List.foldl_cons,mark,none,TreeSet.insertMany_nil]
    exact ih _ (by omega) _

theorem stopped (ok : Expands p h ts x) (b : Nat) (s : TreeSet Nat) :
    plan p.window ts b s = (ts.foldl mark (b,s)).2 := by
  induction ok generalizing b s with
  | nil => rfl
  | cons step more ih =>
    rw [plan]
    split
    next late => exact (expired (.cons step more) _ late _).symm
    next => rw [List.foldl_cons,mark,ih]

theorem budget (ok : Expands p h ts x) (b : Nat) :
    (effort p.window ts b).1 ≤ min ts.length (p.window-b) ∧
    (effort p.window ts b).2 ≤ p.window-b := by
  induction ok generalizing b with
  | nil => simp [effort]
  | @cons h t ts a z step more ih =>
    have inc : 0 < t.size := by rw [← step.size];exact step.positive
    have fit := portion step b
    have e := ih (b+t.size)
    simp only [effort,List.length_cons]
    split <;> simp only <;> omega

theorem planned (ok : Expands p h ts x) :
    (plan p.window ts 0 {}).toList = indices ts := by
  rw [stopped ok,indices];split
  next zero =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j mem
    have hit := TreeSet.mem_toList.mp mem
    rw [mark_iff,Nat.add_zero] at hit
    have used := below (hit.resolve_left (by simp))
    omega
  next => rfl

def extract (w : Nat) (ts : List Token) (a : Array UInt8) :=
  (plan w ts 0 {}).toList.map fun j => a[a.size-1-j]?.getD 0

theorem extract_eq {a : Array UInt8} (ok : Expands p a.toList ts x) :
    extract p.window ts a = pack ts a.toList := by
  rw [extract,planned ok,pack,collect]
  apply List.map_congr_left
  intro j mem
  have le := (possible.mp ⟨_,ok⟩).2.1
  have low := below (membership.mp mem)
  rw [List.getElem?_toArray (xs := a.toList.reverse),List.getElem?_reverse (by omega),Array.length_toList,
    Array.getElem?_toList]

end RCompress.LZ.Credit
