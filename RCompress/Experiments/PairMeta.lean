import RCompress.Formats.Brotli.BrotliPatch
import RCompress.Formats.Brotli.Metadata

namespace RCompress.Brotli.Resize
open Wire

def rawThenMetadata (w : Window) (xs info : Bytes) :=
  let raw := rawBlock w.wire.length xs
  pack (w.wire ++ (raw ++ Meta.chunk true (w.wire.length+raw.length) info))

theorem certificate (t : ContextTables) (d : Sources) {shared : Bool} {w : Window}
    (ok : w.Valid shared) {xs info : Bytes}
    (pos : 0 < xs.length) (cap : xs.length ≤ 65536) (len : info.length ≤ 16777216) :
    Certified t d shared (rawThenMetadata w xs info) xs ⟨w,0,20⟩ := by
  let env := environment t d w
  let pre := rawBlock w.wire.length xs
  let h := History.put {} xs
  let p := w.wire.length+pre.length
  have size : (smallRaw xs.length).length = 20 := by simp [smallRaw]
  have payload : Content env (w.wire.length+(smallRaw xs.length).length) {}
      (.raw xs.length) h
      (List.replicate (padding (w.wire.length+20)) false ++ unpack xs) [] := by
    rw [size]
    exact .literals ⟨rfl,rfl⟩
  have left := Piece.block (smallRaw_read pos cap) payload
  have right : Piece env p h true h (Meta.chunk true p info) []
      (FirstPad.shift (Meta.opening true info.length).length (some 0)) :=
    .block (Meta.header_ok true len) (.skip (raw := info) ⟨rfl,rfl⟩)
  refine ⟨ok,_,_,_,_,.more left (.last right),?_,rfl,rfl,?_⟩
  · simp [h,History.put]
  · simp [FirstPad.split,FirstPad.connect,FirstPad.shift,alignedKind,size]

theorem all_windows (t : ContextTables) (d : Sources) {shared : Bool} {w fresh : Window}
    (ok : w.Valid shared) (legal : fresh.Valid shared) (same : fresh.large = w.large)
    {xs info : Bytes} (pos : 0 < xs.length) (cap : xs.length ≤ 65536)
    (len : info.length ≤ 16777216) (lanes : Nat) :
    let src := rawThenMetadata w xs info
    let edit := (Profile.mk w 0 20).patch src fresh lanes
    decode t d shared xs.length (edit.apply src.toArray) = some xs := by
  have cert := certificate t d ok pos cap len
  have allows : (Profile.mk w 0 20).Allows shared fresh := ⟨legal,same,by simp⟩
  exact decode_iff.mpr ⟨Nat.le_refl _,(cert.correct allows lanes).1⟩

end RCompress.Brotli.Resize
