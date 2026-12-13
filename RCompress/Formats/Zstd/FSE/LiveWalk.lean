import RCompress.Formats.Zstd.FSE.IntervalWalk
import RCompress.Formats.Zstd.FSE.LiveTable

namespace RCompress.Zstd.FSE.Compact

def walk (size : Nat) (cache : Array Cell) : List Nat → List Cell
  | [] => []
  | x::xs =>
    let c := cache[x]?.getD default
    c :: walk size (cache.setIfInBounds x (move size c)) xs

variable {i s l : Nat} {xs : List Nat} {cache : Array Cell} {c : Cell}

theorem length (size : Nat) (cache : Array Cell) (xs : List Nat) :
    (walk size cache xs).length = xs.length := by
  induction xs generalizing cache with
  | nil => rfl
  | cons _ _ ih => rw [walk,List.length_cons,ih,List.length_cons]

theorem walk_at (size : Nat) (atI : xs[i]? = some s) (start : cache[s]? = some c) :
    (walk size cache xs)[i]? = some (jumps size ((xs.take i).count s) c) := by
  induction xs generalizing i cache c with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atI
      subst x
      rw [walk,List.getElem?_cons_zero,start];rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at atI
      rw [walk,List.getElem?_cons_succ,List.take_succ_cons]
      by_cases same : x = s
      · subst x
        rw [start,List.count_cons,ite_eq_left (by simp),jumps]
        apply ih atI
        have bound := (Array.getElem?_eq_some_iff.mp start).choose
        rw [Array.getElem?_setIfInBounds,ite_eq_left rfl,ite_eq_left bound];rfl
      · rw [List.count_cons,ite_eq_right (by simpa using same),Nat.add_zero]
        apply ih atI
        rw [Array.getElem?_setIfInBounds,ite_eq_right (by simp [same]),start]

def initial (l : Nat) (e : Nat × Int) : Cell :=
  ⟨e.1,(Split.normalized l e.2.natAbs).span 0⟩

def fused (l : Nat) (es : Entries) : Table :=
  let order := (symbols l (es.map Prod.snd)).toList
  let cache := (es.map (initial l)).toArray
  ⟨l,(walk (2^l) cache order).toArray⟩

end RCompress.Zstd.FSE.Compact
