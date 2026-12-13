import RCompress.Formats.Brotli.Metadata
import RCompress.Formats.Shared.Split

namespace RCompress.Brotli.Meta
open Wire Shared

def data (w : Window) (xs : Bytes) (size : Nat) (mid finalData : Bytes) :=
  let raw := rawBlock w.wire.length xs
  let a := w.wire.length+raw.length
  let skip := chunk false a mid
  let copy := Split.single false xs.length size
  raw ++ (skip ++ (copy ++ chunk true (a+skip.length+copy.length) finalData))

def emit (w : Window) (xs : Bytes) (size : Nat) (mid finalData : Bytes) :=
  pack (w.wire ++ data w xs size mid finalData)

theorem roundTrip {w : Window} (ctx : ContextTables) (src : Sources)
    (legal : w.Valid false) (base : w.large = false)
    {xs : Bytes} {n : Nat} (pos : 0 < xs.length) (fit : xs.length ≤ 65536)
    (windowFit : xs.length ≤ w.size) (lo : 2 ≤ n) (hi : n ≤ 16777216)
    {mid finalData : Bytes} (left : mid.length ≤ 16777216) (right : finalData.length ≤ 16777216) :
    decode ctx src false (xs.length+n) (emit w xs n mid finalData) =
      some (xs ++ LZ.periodic xs xs.length n) := by
  let e := environment ctx src w
  let h := History.put {} xs
  let ending := Split.grow h xs.length n
  let a := w.wire.length + (rawBlock w.wire.length xs).length
  let b := a + (chunk false a mid).length
  let c := b + (Split.single false xs.length n).length
  have prefixStep := raw_valid e {} w.wire.length pos fit
  have middle := valid false a e h left
  have follow := Split.follow e h pos (by omega) (by simp [h,History.put]) windowFit lo hi
  have applied := follow.block base false b
  have last := valid true c e ending right
  have word := window_read legal []
  rw [List.append_nil] at word
  have out : ending.bytes.toList = xs ++ LZ.periodic xs xs.length n := by
    simp [ending,h,Split.grow,History.put]
  refine decode_iff.mpr ⟨by simp,_,_,_,_,accept_of_run word,?_,out.symm,unpack_pack _⟩
  exact .more prefixStep (.more middle (.more applied (.last last)))

end RCompress.Brotli.Meta
