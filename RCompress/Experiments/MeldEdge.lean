import RCompress.Formats.Deflate.MeldBundle

namespace RCompress.Deflate.Collect.Edge
open Wire LZ Splice

def plain := List.replicate 5 (255 : UInt8)
def tape := plain.map Token.lit
def part := Piece.fixed (body fixedLL fixedD tape)
def packed := pack (encode 0 [part])
def entry := Entry.mk packed [part] (Inspect.data plain) 0
def wrapped := Repack.gFrame (Inspect.data plain) packed

theorem good : Verified entry plain wrapped := by
  have ready : Parts .complete [part] tape :=
    .cons (.fixed (body_encoding.mpr ⟨fixed_ready (literals limits [] plain),rfl⟩)) .nil
  have ok : Accept .complete 32768 [] packed [part] (Credit.bill tape) plain := by
    let p := encode 0 [part]
    refine ⟨List.replicate (padding p.length) false,tape,
      ⟨by simp,⟨trivial,trivial⟩,ready,unpack_pack p⟩,?_,literals ..,rfl⟩
    rw [List.length_replicate];exact Nat.mod_lt _ (by decide)
  exact ⟨⟨rfl,_,ok,by decide +kernel⟩,{},Gzip.default_valid,rfl⟩

def entries := [entry,entry]
def input := wrapped++wrapped
def unshifted := Align.Quote.mk ⟨19,0,1⟩ [.direct,.stored]

theorem accepted : Series entries (plain++plain) input := by
  simpa [entries,input] using Series.cons good (Series.cons good .empty)

theorem choice : unshifted ∈ Align.routes (chunks entries) := by decide +kernel

theorem endpoints (level : Nat) :
    (gzip entries (raw entries)).length+18 = input.length ∧
    (zlib level entries (raw entries)).length+30 = input.length ∧
    unshifted.score.bytes+18+13 = input.length := by
  rw [gzip_size,zlib_size,input,List.length_append,wrapped,Repack.gCost,
    raw,written,pack_length,packed,pack_length]
  decide +kernel

end RCompress.Deflate.Collect.Edge
