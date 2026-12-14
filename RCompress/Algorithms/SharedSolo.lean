import RCompress.Algorithms.SharedFast

namespace RCompress.Deflate.Cache
open LZ

/-- With no alternate parser, bypass even the bounded preview
    decompression. The direct token repair still needs two bytes. -/
def solo (v : Bind.View) :=
  if Credit.stop limits v.tokens = 0 then v.raw
  else Pick.write [] (fastOffer (stats []) (Detach.fresh v))

variable {dict : Option Bytes} {k : Nat} {bs x : Bytes} {v : Bind.View}

theorem standalone (ok : Bind.Source dict k bs v x) : solo v = Detach.chooseRaw v := by
  have e : Credit.stop limits v.tokens = 0 ↔ (Credit.bill v.tokens).seed = 0 := by
    rw [Credit.stop_eq ok.widen,Credit.free,Nat.le_zero]
  have valid : Expands limits [] (Detach.fresh v ++ []) x := by
    rw [List.append_nil];exact Detach.noHistory ok
  have done := emitted valid
  rw [List.append_nil] at done
  simp only [solo,e,stats_eq,offered,Detach.chooseRaw]
  split
  · rfl
  · exact done

def dispatch (options : List Training.Source) (v : Bind.View) :=
  if options.isEmpty then solo v else optimized options v

theorem choice (ok : Bind.Source dict k bs v x) (options : List Training.Source) :
    dispatch options v = Refresh.pick options v := by
  cases options with
  | nil =>
    change solo v = Refresh.pick [] v
    rw [standalone ok]
    simp [Refresh.pick,Refresh.variants,Refresh.portion ok.widen]
  | cons head tail => exact equivalent ok _

end RCompress.Deflate.Cache
