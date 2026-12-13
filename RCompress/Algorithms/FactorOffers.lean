import RCompress.Algorithms.AuxFactor

namespace RCompress.Brotli.Run.Aux.Factor
open Deflate.Describe.Joint (fees plus_some)

def frontier (bs : List Piece) (a : Nat) :=
  (boards bs a).filterMap (opening (rate bs a 0))

def regulars (bs : List Piece) := (List.range 6).flatMap (frontier bs)
def menu (bs : List Piece) := singletons bs ++ regulars bs

variable {bs : List Piece} {o : Offer}

theorem possible (good : Good bs) (candidate : o ∈ regulars bs) :
    Regular bs o ∧ Closed o.es := by
  obtain ⟨d,low,hit⟩ := List.mem_flatMap.mp candidate
  rw [frontier,shared] at hit
  obtain ⟨z,part,tried⟩ := List.mem_filterMap.mp hit
  obtain ⟨s,small,rfl⟩ := List.mem_map.mp part
  obtain ⟨a,head,next⟩ := Option.bind_eq_some_iff.mp tried
  obtain ⟨b,tail,result⟩ := Option.bind_eq_some_iff.mp next
  cases result
  obtain ⟨e,_,⟨len,fit,full,v,fee,price⟩,finish⟩ :=
    (layers_ok bs (List.mem_range.mp low) small).sound 32 (Nat.le_refl _) _ tail
  let R := rate bs d e
  change fees (rate bs d 0) (clOrder.take s) [] = some a at head
  rw [← head_ok bs d e small] at head
  rw [List.length_drop,order_facts.1] at len
  have both : fees R clOrder (List.replicate s 0 ++ b.es) = some (a+v) :=
    (split_fees R small _).trans (plus_some.mpr ⟨a,v,head,fee,rfl⟩)
  have eq := match_grid both
  refine ⟨⟨small,len,fit,full,a+v,?_,by dsimp only;omega⟩,finish⟩
  change total (regular (List.replicate s 0 ++ b.es)) bs = _
  rw [separated good,← eq]
  exact both

theorem covers (good : Good bs) (ok : Regular bs o) :
    ∃ y ∈ regulars bs, y.price ≤ o.price := by
  obtain ⟨hit,len,small,full,n,paid,bill⟩ := ok
  have inside := grid_mem (padded_small o.skip small)
  let d := (gridOf o.ds).copy
  let e := (gridOf o.ds).zero
  have low : d < 6 ∧ e < 6 := by
    obtain ⟨i,li,m⟩ := List.mem_flatMap.mp inside
    obtain ⟨j,lj,h⟩ := List.mem_map.mp m
    change Grid.mk i j = gridOf o.ds at h
    unfold d e
    rw [← h]
    exact ⟨List.mem_range.mp li,List.mem_range.mp lj⟩
  let R := rate bs d e
  rw [separated good,Offer.ds,split_fees _ hit] at paid
  obtain ⟨a,b,first,second,rfl⟩ := plus_some.mp paid
  let x : Choice := ⟨o.es,b+(fields o.es).length⟩
  have valid : Valid R (clOrder.drop o.skip) 32 x :=
    ⟨by rw [List.length_drop,order_facts.1];exact len,small,full,b,second,rfl⟩
  obtain ⟨y,found,cheaper⟩ := (layers_ok bs low.1 hit).cover 32 (Nat.le_refl _) e low.2 _ valid
  refine ⟨⟨o.skip,y.es,2+a+y.price⟩,List.mem_flatMap.mpr ⟨d,List.mem_range.mpr low.1,?_⟩,?_⟩
  · change _ ∈ frontier bs d
    rw [frontier,shared]
    refine List.mem_filterMap.mpr ⟨_,List.mem_map.mpr ⟨_,hit,rfl⟩,?_⟩
    change fees R (clOrder.take o.skip) [] = some a at first
    rw [head_ok bs d e hit] at first
    simp [opening,first,found]
  · dsimp only [x] at cheaper ⊢;omega

end RCompress.Brotli.Run.Aux.Factor
