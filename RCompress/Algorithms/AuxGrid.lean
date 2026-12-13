import RCompress.Algorithms.AuxTable

namespace RCompress.Brotli.Run.Aux
open Deflate.Describe.Joint (Tariff fees plus plus_assoc plus_some plus_zero)
open PrefixCode

structure Offer where
  skip : Nat
  es : List Nat
  price : Nat
  deriving Inhabited, Repr, DecidableEq, BEq

def skips := [0,2,3]
def Offer.ds (o : Offer) := List.replicate o.skip 0 ++ o.es

structure Regular (bs : List Piece) (o : Offer) : Prop where
  skipsOK : o.skip ∈ skips
  len : o.es.length ≤ 18-o.skip
  small : Small o.es
  full : area o.es = 32
  charged : ∃ n, total (regular o.ds) bs = some n ∧ o.price = 2+(fields o.es).length+n

/-- The front three columns are optional. All three openings share
    their complete suffix table. -/
def boards (R : Tariff) : List (Nat × Cells) :=
  let b3 := solveTable R (clOrder.drop 3)
  let b2 := makeRow (R 3) b3
  let b0 := makeRow (R 1) (makeRow (R 2) b2)
  [(0,b0),(2,b2),(3,b3)]

theorem shared (R : Tariff) :
    boards R = skips.map (fun k => (k,solveTable R (clOrder.drop k))) := by rfl

def opening (R : Tariff) (z : Nat × Cells) : Option Offer := do
  let a ← fees R (clOrder.take z.1) []
  let b ← cell z.2 32
  return ⟨z.1,b.es,2+a+b.price⟩

def frontier (R : Tariff) := (boards R).filterMap (opening R)

def grids := (List.range 6).flatMap fun a => (List.range 6).map (Grid.mk a)
def regulars (bs : List Piece) := grids.flatMap fun g => frontier (tariff bs g)

variable {R : Tariff} {ws ds es : List Nat} {g : Grid} {bs : List Piece} {o : Offer}
  {k : Nat}

theorem skip_size (hit : k ∈ skips) : k ≤ 3 := by simp [skips] at hit;omega

theorem prepend_fees (R : Tariff) (left right es : List Nat) :
    fees R (left ++ right) (List.replicate left.length 0 ++ es) =
      plus (fees R left []) (fees R right es) := by
  induction left with
  | nil => simp [fees,plus_zero]
  | cons w left ih =>
    simp only [List.cons_append,List.length_cons,List.replicate_succ,fees,List.headD_cons,
      List.tail_cons,ih,plus_assoc];rfl

theorem split_fees (R : Tariff) (hit : k ∈ skips) (es : List Nat) :
    fees R clOrder (List.replicate k 0 ++ es) =
      plus (fees R (clOrder.take k) []) (fees R (clOrder.drop k) es) := by
  have x := prepend_fees R (clOrder.take k) (clOrder.drop k) es
  rw [List.take_append_drop,List.length_take,order_facts.1,Nat.min_eq_left
    (show k ≤ 18 by have := skip_size hit;omega)] at x
  exact x

theorem possible (good : Good bs) (candidate : o ∈ regulars bs) :
    Regular bs o ∧ Closed o.es := by
  obtain ⟨g,_,hit⟩ := List.mem_flatMap.mp candidate
  let R := tariff bs g
  rw [frontier,shared] at hit
  obtain ⟨z,part,tried⟩ := List.mem_filterMap.mp hit
  obtain ⟨s,small,rfl⟩ := List.mem_map.mp part
  obtain ⟨a,head,next⟩ := Option.bind_eq_some_iff.mp tried
  obtain ⟨b,tail,result⟩ := Option.bind_eq_some_iff.mp next
  cases result
  obtain ⟨⟨len,fit,full,v,fee,price⟩,finish⟩ :=
    (solved R (clOrder.drop s) 32 (Nat.le_refl _)).sound _ tail
  rw [List.length_drop,order_facts.1] at len
  have both : fees R clOrder (List.replicate s 0 ++ b.es) = some (a+v) :=
    (split_fees R small _).trans (plus_some.mpr ⟨a,v,head,fee,rfl⟩)
  have eq := match_grid both
  refine ⟨⟨small,len,fit,full,a+v,?_,by dsimp only;omega⟩,finish⟩
  change total (regular (List.replicate s 0 ++ b.es)) bs = _
  rw [separated good,← eq]
  exact both

theorem grid_mem (small : Small ds) : gridOf ds ∈ grids := by
  have limit (i : Nat) : width ds i < 6 := by
    by_cases fit : i < ds.length
    · rw [width,List.getElem?_eq_getElem fit,Option.getD_some]
      exact small _ (List.getElem_mem fit)
    · rw [width,List.getElem?_eq_none (by omega)];exact Nat.zero_lt_succ _
  have a := position ds (i := 8) (w := 16) rfl
  have b := position ds (i := 6) (w := 17) rfl
  rw [gridOf,a,b]
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (limit 8),
    List.mem_map.mpr ⟨_,List.mem_range.mpr (limit 6),rfl⟩⟩

theorem padded_small (s : Nat) (ok : Small es) : Small (List.replicate s 0 ++ es) := by
  refine List.forall_mem_append.mpr ⟨fun i m => ?_,ok⟩
  rw [List.eq_of_mem_replicate m];decide

theorem covers (good : Good bs) (ok : Regular bs o) :
    ∃ y ∈ regulars bs, y.price ≤ o.price := by
  obtain ⟨hit,len,small,full,n,paid,bill⟩ := ok
  have inside := grid_mem (padded_small o.skip small)
  let R := tariff bs (gridOf o.ds)
  rw [separated good,Offer.ds,split_fees _ hit] at paid
  obtain ⟨a,b,first,second,rfl⟩ := plus_some.mp paid
  let x : Choice := ⟨o.es,b+(fields o.es).length⟩
  have valid : Valid R (clOrder.drop o.skip) 32 x :=
    ⟨by rw [List.length_drop,order_facts.1];exact len,small,full,b,second,rfl⟩
  obtain ⟨y,found,cheaper⟩ := (solved R (clOrder.drop o.skip) 32 (Nat.le_refl _)).cover _ valid
  refine ⟨⟨o.skip,y.es,2+a+y.price⟩,List.mem_flatMap.mpr ⟨_,inside,?_⟩,?_⟩
  · change _ ∈ frontier R
    rw [frontier,shared]
    refine List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨_,hit,rfl⟩,?_⟩
    change fees R (clOrder.take o.skip) [] = some a at first
    simp [opening,first,found]
  · dsimp only [x] at cheaper ⊢;omega

end RCompress.Brotli.Run.Aux
