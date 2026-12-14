import RCompress.Formats.Container.Archive
import RCompress.Algorithms.ExactPadding
import RCompress.Algorithms.FooterPromise

namespace RCompress.Container.Footer.Pairs

/-- One empty, visible resource. Both reversed integers are zero
    written in nine bytes. Only the outer length varies. -/
def front : Bytes := [145,10,66,82,4,3,2,0,0]
def data : Bytes := 10::((Pad.field 9 0).reverse++(Pad.field 9 0).reverse)
def first : Bytes := front++Pad.field 9 19++data
def second : Bytes := front++[0]++Pad.field 8 19++data
def invalid : Bytes := front++(Pad.field 9 19).set 0 148++data
def empty : Footer := ⟨0,0⟩

theorem local_results :
    locateEnd first.toArray = some (empty,28) ∧
    locateEnd second.toArray = some (empty,27) ∧
    locateEnd invalid.toArray = none := by decide +kernel

theorem collision :
    first.length = 37 ∧ second.length = 37 ∧ invalid.length = 37 ∧
    first.reverse.take 26 = second.reverse.take 26 ∧
    first.reverse.take 27 = invalid.reverse.take 27 := by decide +kernel

theorem structure_ok : (inspect {} first).isSome ∧ (inspect {} second).isSome ∧
    (inspect {} invalid).isNone := by decide +kernel

theorem accepted (s : Brotli.Standard) :
    unpack {} s 0 first = some [[]] ∧ unpack {} s 0 second = some [[]] := by
  exact ⟨rfl,rfl⟩

end RCompress.Container.Footer.Pairs
