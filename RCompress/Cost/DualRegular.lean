import RCompress.Cost.DualOpen
import RCompress.Formats.Brotli.Rebalance
import RCompress.Algorithms.FlatDispatch

namespace RCompress.Brotli.Run.Dual
open PrefixCode Wire
open Deflate.Describe.Joint (fees)

variable {o : Aux.Offer} {bs : List Piece} {ws : List Nat} {n : Nat} {a : Alphabet}

theorem paired (good : Good bs) (price : Aux.Regular bs o) (p : Nat) :
    estimate p bs ≤ 32*(o.price-2-2*o.es.length) + p*32 := by
  obtain ⟨skip,len,small,full,m,paid,cost⟩ := price
  rw [separated good] at paid
  let ds := o.ds
  have fit : Aux.Small ds := Aux.padded_small _ small
  have grid := Aux.grid_mem fit
  obtain ⟨u,i,mem⟩ := List.mem_flatMap.mp grid
  obtain ⟨v,j,same⟩ := List.mem_map.mp mem
  have formula := relaxed p fit paid
  have lower := split p good (List.mem_range.mp i) (List.mem_range.mp j)
  rw [Aux.Factor.rate,show Grid.mk u v = gridOf ds from same] at lower
  refine Nat.le_trans lower (Nat.le_trans formula ?_)
  have a : Aux.area ds = 32 := by
    simp [ds,Aux.Offer.ds,Aux.area,mass,List.map_replicate,Brotli.cost] at full ⊢
    exact full
  have charge : FlatCost.above ds = FlatCost.above o.es := by
    simp [ds,Aux.Offer.ds,FlatCost.above,show FlatCost.penalty 0 = 0 by rfl]
  rw [a,charge,cost,(FlatCost.charge o.es).1];omega

def predict (p : Nat) (ws : List Nat) :=
  2 + 2*span ws + ((estimate p (pieces 8 ws)+31)/32-p)

theorem against_regular (ok : Aux.Input n ws)
    (whole : Aux.Regular (pieces 8 ws) o)
    (quote : Aux.Quoted (pieces 8 ws) o (.regular a)) (p : Nat) :
    predict p ws ≤ o.price := by
  obtain ⟨ops,t,on,run,_,_⟩ := Aux.source ok quote
  obtain ⟨skip,built,parsed,_,paid⟩ := quote
  have grammar : complete 5 (placeLengths o.ds) = some (.regular a) := by
    unfold buildCL at built
    dsimp only at built
    split at built
    · split at built <;> cases built
    · exact built
  have code := required_span ok.bound skip run on grammar
  have cheap := paired (pieces_good _ _ ok.bound) whole p
  obtain ⟨_,_,cost⟩ := paid
  have := (fields_cost o.es).1
  rw [predict];omega

end RCompress.Brotli.Run.Dual
