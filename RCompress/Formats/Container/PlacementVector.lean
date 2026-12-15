import RCompress.Formats.Container.PlacementPrices

namespace RCompress.Container.Placement.Trade
open Builder

def Source (ps : List Piece) :=
  (∀ v ∈ ps, Chunk.Writable v) ∧ (rows ps).filterMap Located.directory = [] ∧
    (rows ps).filterMap Located.footer = []

theorem split_ok (s : Split) : Source (s.front++s.back) ↔ s.Plain := by
  rw [Source,Batch.divide];rfl

theorem Source.every {ps : List Piece} (ok : Source ps) (i : Nat) :
    (Batch.gap ps i).Plain := (split_ok _).mp (by rw [Batch.joined];exact ok)

def candidates (ps : List Piece) : List (Option Site) :=
  let b := basis ps
  let pairs := (scan (rows ps)).reverse.zip (Batch.spans ps)
  pairs.zipIdx.map (fun z => evaluate b z.1.1 z.2 z.1.2)

/-- Keep every successful cut with its original query index, in
    order from the end of the file toward the start. -/
def live (ps : List Piece) := (candidates ps).filterMap id

theorem slots (ps : List Piece) : (candidates ps).length = ps.length+1 := by
  rw [candidates]
  simp only [List.length_map,List.length_zipIdx,List.length_zip,List.length_reverse,
    no_copy,count,rows_length,Batch.count,Nat.min_self]

theorem one {ps : List Piece} {i : Nat} (h : i ≤ ps.length) (x : Nat)
    (known : (Batch.spans ps)[i]? = some x) :
    (candidates ps)[i]? = some (evaluate (basis ps) (describe (Batch.gap ps i)) i x) := by
  simp only [candidates,List.getElem?_map,List.getElem?_zipIdx,no_copy,List.zip,
    List.getElem?_zipWith,lookup h,known,Option.map_some,Nat.zero_add]

theorem measured_at (p : Profile) {ps : List Piece} (ok : Source ps) {i : Nat}
    (h : i ≤ ps.length) : (candidates ps)[i]? = some (observe p (Batch.gap ps i)) := by
  have read : i < (Batch.spans ps).length := by rw [Batch.count];omega
  have hit := List.getElem?_eq_getElem read
  rw [one h _ hit,query p h (ok.every _) hit]

theorem present (p : Profile) {ps : List Piece} (ok : Source ps) {a : Site} :
    a ∈ live ps ↔ ∃ i, i ≤ ps.length ∧ observe p (Batch.gap ps i) = some a := by
  rw [live,List.mem_filterMap]
  constructor
  · rintro ⟨x,h,eq⟩
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp h
    have bound := (List.getElem?_eq_some_iff.mp atI).choose
    rw [slots] at bound
    replace bound : i ≤ ps.length := by omega
    rw [measured_at p ok bound] at atI
    exact ⟨i,bound,by rw [Option.some.inj atI];exact eq⟩
  · rintro ⟨i,h,hit⟩
    exact ⟨_,List.mem_iff_getElem?.mpr ⟨i,measured_at p ok h⟩,hit⟩

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Builder

theorem sum_le {xs ys : List Nat} (h : xs.Sublist ys) : xs.sum ≤ ys.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [List.sum_cons];omega
  | cons_cons _ _ ih => rw [List.sum_cons,List.sum_cons];omega

theorem mass_le {xs ys : List Located} (h : xs.Sublist ys) : mass xs ≤ mass ys :=
  sum_le ((h.filterMap _).map _)

theorem position_le {xs ys : List Located} (h : xs.Sublist ys) :
    (leftOf xs).pos ≤ (leftOf ys).pos :=
  Nat.add_le_add_left (sum_le (h.map _)) _

theorem parts (s : Split) : s.left.length = s.front.length := rows_length _

theorem previous {ps : List Piece} {i : Nat} :
    (Batch.gap ps i).left = (rows ps).take (ps.length-i) ∧
    (Batch.gap ps i).right = (rows ps).drop (ps.length-i) := by
  let s := Batch.gap ps i
  have length : s.left.length = ps.length-i := by rw [parts];simp [s,Batch.gap]
  have eq : rows ps = s.left++s.right := by rw [← Batch.divide];simp only [s,Batch.joined]
  rw [eq,← length,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

def OrderedPair (x y : Site) :=
  x.query < y.query ∧ y.pos ≤ x.pos ∧ y.left ≤ x.left ∧ x.right ≤ y.right ∧
    Before y.cost x.cost

theorem raised {ps : List Piece} {i j : Nat} (lt : i < j) :
    (Batch.gap ps j).pos ≤ (Batch.gap ps i).pos ∧
    mass (Batch.gap ps j).left ≤ mass (Batch.gap ps i).left ∧
    mass (Batch.gap ps i).right ≤ mass (Batch.gap ps j).right := by
  have sub : (Batch.gap ps j).left.Sublist (Batch.gap ps i).left := by
    rw [previous.1,previous.1]
    exact List.take_sublist_take_left (by omega)
  have other : (Batch.gap ps i).right.Sublist (Batch.gap ps j).right := by
    rw [previous.2,previous.2]
    exact List.drop_sublist_drop_left _ (by omega)
  rw [← progress,← progress]
  exact ⟨position_le sub,mass_le sub,mass_le other⟩

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade

def record (ps : List Piece) (i x : Nat) : Site :=
  let s := Batch.gap ps i
  ⟨i,s.pos,x,mass s.left,mass s.right,price (basis ps).bytes s.pos (mass s.left) (mass s.right) x⟩

theorem row {ps : List Piece} {i : Nat} {z : Site}
    (h : (candidates ps)[i]? = some (some z)) :
    ∃ x, z = record ps i x := by
  have within := (List.getElem?_eq_some_iff.mp h).choose
  rw [slots] at within
  have hit := List.getElem?_eq_getElem (l := Batch.spans ps) (i := i) (by rw [Batch.count];exact within)
  rw [one (by omega) _ hit,Option.some.injEq,evaluate] at h
  split at h
  · cases h
    exact ⟨_,by rw [progress];rfl⟩
  · contradiction

theorem coherent {ps : List Piece} {x : Site} (mem : x ∈ live ps) :
    x.cost.queue = max x.left x.right := by
  obtain ⟨o,h,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp h
  change o = some x at eq
  subst o
  obtain ⟨a,rfl⟩ := row k
  rfl

theorem physical {ps : List Piece} {i j a b : Nat} (lt : i < j) :
    OrderedPair (record ps i a) (record ps j b) := by
  obtain ⟨pos,l,r⟩ := raised (ps := ps) lt
  exact ⟨lt,pos,l,r,geometry _ _ _ _ _ _ _ pos⟩

theorem ordered (ps : List Piece) : (live ps).Pairwise OrderedPair := by
  rw [live,List.pairwise_filterMap,List.pairwise_iff_getElem]
  intro i j hi hj lt x hx y hy
  obtain ⟨a,rfl⟩ := row ((List.getElem?_eq_getElem hi).trans (congrArg some hx))
  obtain ⟨b,rfl⟩ := row ((List.getElem?_eq_getElem hj).trans (congrArg some hy))
  exact physical lt

end RCompress.Container.Placement.Trade
