import RCompress.Formats.Container.PeakPlacement
import RCompress.Formats.Container.ArchiveProfile
import RCompress.Experiments.Container

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream.Pressure Builder Trade

/-- Extend the existing legality cursors with one maximum each. -/
abbrev Prefix := Trade.Left × Nat
abbrev Suffix := Trade.Right × Nat
abbrev View := Prefix × Suffix

def forward (z : Prefix) (a : Located) : Prefix :=
  let u := Trade.forward z.1 a
  (u,max z.2 (max u.seen (z.1.seen+extra a.chunk)))

def backward (a : Located) (z : Suffix) : Suffix :=
  let u := Trade.backward a z.1
  (u,max (u.future+extra a.chunk) z.2)

def scan (xs : List Located) :=
  (xs.scanl forward (beginL,0)).zip (xs.scanr backward (beginR,0))

def leftOf (xs : List Located) : Prefix :=
  (Trade.leftOf xs,(tally .stream xs).past)

def rightOf (xs : List Located) : Suffix :=
  (Trade.rightOf xs,(tally .stream xs).future)

def describe (s : Split) : View := (leftOf s.left,rightOf s.right)

theorem push_eq (xs : List Located) (a : Located) :
    forward (leftOf xs) a = leftOf (xs++[a]) := by
  have h : Trade.forward (Trade.leftOf xs) a = Trade.leftOf (xs++[a]) := by
    rw [Trade.forward,Trade.saved]
    exact Trade.left_next _ _
  apply Prod.ext
  · exact h
  · simp only [forward,leftOf,h]
    simp only [Trade.leftOf,Trade.mass_add,Trade.mass_one,snoc,
      join,atom,Reader.pay,measure]
    omega

theorem pull_eq (xs : List Located) (a : Located) :
    backward a (rightOf xs) = rightOf (a::xs) := by
  have h : Trade.backward a (Trade.rightOf xs) = Trade.rightOf (a::xs) := by
    rw [← Trade.right_next,Trade.backward,Trade.retreat,Trade.saved]
    rcases a with ⟨_,⟨_,_,v⟩⟩
    cases v <;> rfl
  apply Prod.ext
  · exact h
  · simp only [backward,rightOf,h]
    simp only [Trade.rightOf,futureCons]
    rfl

theorem march (xs : List Located) : xs.foldl forward (beginL,0) = leftOf xs :=
  online forward leftOf push_eq [] xs

theorem back (xs : List Located) : xs.foldr backward (beginR,0) = rightOf xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons,ih,pull_eq]

theorem count (xs : List Located) : (scan xs).length = xs.length+1 := by simp [scan]

theorem gap (a b : List Located) :
    (scan (a++b))[a.length]? = some (leftOf a,rightOf b) := by
  rw [List.getElem?_eq_getElem (by rw [count,List.length_append];omega)]
  simp only [scan,List.getElem_zip,List.getElem_scanl,List.getElem_scanr,
    List.take_left,List.drop_left,march,back]

theorem located (s : Split) :
    (scan (rows (s.front++s.back))).reverse[s.back.length]? = some (describe s) := by
  rw [Batch.divide,List.getElem?_reverse (by rw [count,List.length_append,Batch.size];omega)]
  rw [count,List.length_append,Batch.size,show s.left.length+s.back.length+1-1-s.back.length =
    s.left.length by omega]
  exact gap _ _

theorem lookup {ps : List Piece} {i : Nat} (ok : i ≤ ps.length) :
    (scan (rows ps)).reverse[i]? = some (describe (Batch.gap ps i)) := by
  have eq := located (Batch.gap ps i)
  rw [Batch.joined,Batch.back ok] at eq
  exact eq

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open Builder Trade

def quote (b : Basis) (v : View) (i x : Nat) : Option Site :=
  (Trade.evaluate b (v.1.1,v.2.1) i x).map
    (replace (max v.1.2 (1+SelfSize.width v.1.1.pos)) v.2.2)

def candidates (ps : List Piece) : List (Option Site) :=
  let paired := (scan (rows ps)).reverse.zip (Batch.spans ps)
  let b := basis ps
  paired.zipIdx.map (fun z => quote b z.1.1 z.2 z.1.2)

def live (ps : List Piece) := (candidates ps).filterMap id

theorem slots (ps : List Piece) : (candidates ps).length = ps.length+1 := by
  rw [candidates]
  simp only [List.length_map,List.length_zipIdx,List.length_zip,List.length_reverse,
    count,Trade.rows_length,Batch.count,Nat.min_self]

theorem entry {ps : List Piece} {i x : Nat} (h : i ≤ ps.length)
    (atI : (Batch.spans ps)[i]? = some x) :
    (candidates ps)[i]? = some (quote (basis ps) (describe (Batch.gap ps i)) i x) := by
  simp only [candidates,List.getElem?_map,List.getElem?_zipIdx,List.zip,
    List.getElem?_zipWith,lookup h,atI,Option.map_some,Nat.zero_add]

theorem equivalent (ps : List Piece) (i x : Nat) :
    quote (basis ps) (describe (Batch.gap ps i)) i x =
    (Trade.evaluate (basis ps) (Trade.describe (Batch.gap ps i)) i x).map (reprice ps) := by
  let u := Batch.gap ps i
  have same : ((describe u).1.1,(describe u).2.1) = Trade.describe u := rfl
  have pos : (describe u).1.1.pos = u.pos := progress u
  rw [quote,same,pos,Trade.evaluate]
  split <;> rfl

theorem batch (ps : List Piece) :
    candidates ps = (Trade.candidates ps).map (Option.map (reprice ps)) := by
  apply List.ext_getElem?
  intro i
  by_cases le : i ≤ ps.length
  · have atI := List.getElem?_eq_getElem (l := Batch.spans ps) (i := i)
      (by rw [Batch.count];omega)
    rw [entry le atI,List.getElem?_map,Trade.one le _ atI,Option.map_some,equivalent]
  · rw [List.getElem?_eq_none (by rw [slots];omega),
      List.getElem?_eq_none (by rw [List.length_map,Trade.slots];omega)]

theorem all (ps : List Piece) : live ps = oracle ps := by
  rw [live,batch,oracle,Trade.live,List.filterMap_map,List.map_filterMap]
  rfl

theorem shape (ps : List Piece) : Trade.Layout (live ps) := by
  rw [all];exact layout _

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open Builder Trade

/-- Row visits for pressure alone, excluding the placement price sweep,
    the existing legality fields and final comparisons. -/
def replayVisits (ps : List Piece) :=
  ((Trade.live ps).map (fun a =>
    let u := Batch.gap ps a.query
    u.left.length+u.right.length)).sum

def scanVisits (ps : List Piece) :=
  let xs := rows ps
  ((xs.scanl forward (beginL,0)).length-1) + ((xs.scanr backward (beginR,0)).length-1)

theorem work (ps : List Piece) :
    replayVisits ps = (Trade.live ps).length * ps.length ∧
    scanVisits ps = 2*ps.length ∧
    (scanVisits ps < replayVisits ps ↔ 0 < ps.length ∧ 2 < (Trade.live ps).length) := by
  have charge (a : Site) :
      (Batch.gap ps a.query).left.length + (Batch.gap ps a.query).right.length = ps.length := by
    rw [← List.length_append,← Batch.divide,Batch.joined,Trade.rows_length]
  have replay : replayVisits ps = (Trade.live ps).length*ps.length := by
    simp only [replayVisits,charge,List.map_const',List.sum_replicate_nat]
  have scan : scanVisits ps = 2*ps.length := by simp [scanVisits,Trade.rows_length,Nat.two_mul]
  refine ⟨replay,scan,?_⟩
  rw [scan,replay]
  by_cases empty : ps.length = 0
  · simp [empty]
  · have pos : 0 < ps.length := by omega
    rw [and_iff_right pos,Nat.mul_lt_mul_right pos]

end RCompress.Container.Placement.Joint
