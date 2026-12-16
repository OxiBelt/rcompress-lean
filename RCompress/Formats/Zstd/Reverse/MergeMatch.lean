import RCompress.Formats.Zstd.Reverse.MergeLiteral

namespace RCompress.Zstd.Backward.Fuse
open RCompress.Zstd.Quotient RCompress.Zstd.Seq FSE RCompress.Wire

def minFee (i : Nat) :=
  min (atCell ml 0 i).2 (min (atCell ml 1 i).2 (atCell ml 2 i).2)

def width (x : Nat) := (Band.selected matchBands x).width

def checkRow (x y : Band × Nat) :=
  let upper := width (min 131074 (x.1.last+y.1.last))
  let paid := x.1.width+y.1.width+minFee x.2
  decide (upper+2 ≤ paid ∧ upper+8 ≤ paid+minFee y.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem pairs : matchBands.zipIdx.all (fun x => matchBands.zipIdx.all (checkRow x)) := by
  decide +kernel

theorem sorted : matchBands.Pairwise (fun a b => a.width ≤ b.width) := by decide +kernel

theorem charge_check :
    (List.range 3).all (fun s => (List.range matchBands.length).all fun i =>
      let z := atCell ml s i
      decide (z.1 < 3 ∧ minFee i ≤ z.2 ∧ z.2 ≤ 6)) := by decide +kernel

theorem range {s i : Nat} (state : s < 3) (inside : i < matchBands.length) :
    (atCell ml s i).1 < 3 ∧ minFee i ≤ (atCell ml s i).2 ∧ (atCell ml s i).2 ≤ 6 := by
  have row := List.all_eq_true.mp charge_check s (List.mem_range.mpr state)
  exact of_decide_eq_true (List.all_eq_true.mp row _ (List.mem_range.mpr inside))

variable {x y : Nat}

theorem growth (a : 3 ≤ x) (b : 3 ≤ y) (c : x+y ≤ 131074) :
    let paid := width x + width y + minFee (Band.find x matchBands)
    width (x+y)+2 ≤ paid ∧ width (x+y)+8 ≤ paid+minFee (Band.find y matchBands) := by
  obtain ⟨i,hx,_,endx,_⟩ := Band.locate match_valid a (by omega)
  obtain ⟨j,hy,_,endy,_⟩ := Band.locate match_valid b (by omega)
  have xx : (i,Band.find x matchBands) ∈ matchBands.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hx
  have yy : (j,Band.find y matchBands) ∈ matchBands.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hy
  have test := List.all_eq_true.mp (List.all_eq_true.mp pairs _ xx) _ yy
  have le := Band.selected_mono sorted match_valid (x := x+y)
    (y := min 131074 (i.last+j.last)) (by omega) (by omega) (by omega)
  have limits := of_decide_eq_true test
  simp only [width] at limits
  simp only [width,Band.selected_at hx,Band.selected_at hy]
  omega

theorem mergeLength {s : Nat} (state : s < 3) (last : Bool)
    (a : 3 ≤ x) (b : 3 ≤ y) (c : x+y ≤ 131074) :
    Saves ml s (Band.find x matchBands) (Band.find y matchBands) (Band.find (x+y) matchBands)
      last (width x+width y) (width (x+y)) 1 := by
  have h := growth a b c
  have step := range state (Band.find_lt match_valid b (by omega))
  have old := range step.1 (Band.find_lt match_valid a (by omega))
  have new := range state (Band.find_lt match_valid (x := x+y) (by omega) (by omega))
  have credit := penalty_le (atCell ml s (Band.find (x+y) matchBands)).1
    (atCell ml (atCell ml s (Band.find y matchBands)).1 (Band.find x matchBands)).1
  unfold Saves
  dsimp only
  split <;> omega

end RCompress.Zstd.Backward.Fuse
