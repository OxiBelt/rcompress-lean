import RCompress.Algorithms.PatternProof
import Std

namespace RCompress.Adler.Recover
open Std

def oddOffsets := (List.range 128).map (fun k => 2*k+1)

theorem odd_iff {i : Nat} : i ∈ oddOffsets ↔ i < 256 ∧ i%2 = 1 := by
  simp only [oddOffsets,List.mem_map,List.mem_range]
  exact ⟨fun ⟨_,h,eq⟩ => by omega,fun _ => ⟨i/2,by omega,by omega⟩⟩

/-- Retry at most 128 middle positions. The first successful one
    selects the adjacent-byte specialization when possible. -/
def wideAt (s : TreeSet Nat) (j : Nat) : Option Pattern :=
  if j+256 ∈ s then
    (oddOffsets.find? fun i => j+i ∈ s).map (Pattern.wide j)
  else none

def findWide (js : List Nat) :=
  js.findSome? (wideAt (TreeSet.ofList js))

def findPair (js : List Nat) :=
  let s := TreeSet.ofList js
  js.find? (fun j => j+1 ∈ s)

def choose (js : List Nat) :=
  match findWide js with
  | some p => p
  | none =>
    match findPair js with
    | some j => Pattern.adjacent j
    | none => (js.head?.map Pattern.single).getD .plain

def Fits (js : List Nat) : Pattern → Prop
  | .plain => True
  | .single j => j ∈ js
  | .adjacent j => j ∈ js ∧ j+1 ∈ js
  | .wide j i => j ∈ js ∧ j+i ∈ js ∧ j+256 ∈ js ∧ i < 256 ∧ i%2 = 1

variable {js : List Nat} {p : Pattern} {j : Nat}

theorem wide (ok : findWide js = some p) : Fits js p ∧ p.positions.length = 3 := by
  obtain ⟨xs,start,ys,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp ok
  have inside : start ∈ js := by rw [eq];simp
  rw [wideAt] at hit;split at hit
  next last =>
    obtain ⟨i,choice,rfl⟩ := Option.map_eq_some_iff.mp hit
    have member := List.find?_some choice
    exact ⟨⟨inside,by simpa using member,by simpa using last,
      odd_iff.mp (List.mem_of_find?_eq_some choice)⟩,rfl⟩
  next => contradiction

theorem miss (notFound : findWide js = none) (j i : Nat) : ¬ Fits js (.wide j i) := by
  rintro ⟨lo,mid,hi,odd⟩
  have stop := List.findSome?_eq_none_iff.mp notFound j lo
  simp only [wideAt,TreeSet.mem_ofList,List.contains_iff_mem,hi,↓reduceIte,
    Option.map_eq_none_iff,List.find?_eq_none] at stop
  exact stop i (odd_iff.mpr odd) (by simpa using mid)

theorem pair (ok : findPair js = some j) : Fits js (.adjacent j) := by
  unfold findPair at ok
  have e := List.find?_some ok
  exact ⟨List.mem_of_find?_eq_some ok,by simpa using e⟩

theorem noPair (no : findPair js = none) (j : Nat) : ¬ Fits js (.adjacent j) := by
  rintro ⟨lo,hi⟩
  exact List.find?_eq_none.mp no j lo (by simpa using hi)

end RCompress.Adler.Recover
