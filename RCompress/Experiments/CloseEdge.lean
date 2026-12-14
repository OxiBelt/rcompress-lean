import RCompress.Formats.Deflate.PatchLink
import RCompress.Cost.CloseLimits
import RCompress.Cost.PadCensus

namespace RCompress.Deflate.Allocate.Edge
open Wire LZ Splice

def msg := List.replicate 7 (255 : UInt8)
def ts := msg.map Token.lit
def tape := [Piece.fixed (body fixedLL fixedD ts)]
def raw := pack (encode 0 tape ++ Pad.expensive)
def last := pack (fixedBlock true [])
def input := Gzip.wrap {} msg raw ++ Gzip.wrap {} [] last

theorem left : Accept .complete 32768 [] raw tape (Credit.bill ts) msg := by
  have parts : Parts .complete tape ts :=
    .cons (.fixed (body_encoding.mpr ⟨fixed_ready (literals limits [] msg),rfl⟩)) .nil
  have len : (encode 0 tape ++ Pad.expensive).length = 80 := by decide +kernel
  have shape : Layout .complete 0 (unpack raw) tape ts Pad.expensive :=
    ⟨by decide +kernel,⟨trivial,trivial⟩,parts,by
      rw [raw,unpack_pack,align_already (by rw [len])]⟩
  exact ⟨_,_,shape,by decide +kernel,literals ..,rfl⟩

theorem sizes : raw.length = 10 ∧ last.length = 2 ∧ input.length = 48 := by
  simp only [input,List.length_append,Gzip.wrap,little_length,raw,last,pack_length,
    show ({} : Gzip.Header).bytes.length = 10 from by decide +kernel]
  decide +kernel

theorem bound {pad : List Piece} (law : EditBudget.Legal tape 1 pad)
    (cost : EditBudget.actual raw tape pad ≤ 1) :
    41 ≤ (Gzip.wrap {} msg (Align.commit (tape++pad) ++ last)).length := by
  have hint : Pad.trailing raw tape = Pad.expensive := by
    have len : (encode 0 tape ++ Pad.expensive).length = 80 := by decide +kernel
    rw [Pad.trailing,Align.position,Align.end_eq,Align.endAt,Nat.zero_add,
      raw,unpack_pack,align_already (by rw [len]),List.drop_left]
  have p : Align.endAt 0 tape = 73 := by decide +kernel
  have loc := Patch.located left
  rw [hint] at loc
  have ne := List.length_pos_iff.mpr (List.ne_nil_of_mem (Patch.flagged loc law.aligned))
  unfold EditBudget.actual at cost
  have eq : (Patch.changed raw (Align.commit (tape++pad))).length = 1 := by omega
  have fits : Pad.Fits (Align.endAt 0 tape) 1 Pad.expensive pad :=
    ⟨law.blocks,law.fits,by rw [← Align.append];exact law.aligned,
      (Patch.exactCount loc law.aligned).1.mp eq⟩
  have exact : Pad.pick (Align.endAt 0 tape) 1 Pad.expensive = some .tree := by
    rw [p,Pad.canonical];exact Pad.tight.1
  have ticket := Pad.optimal loc.padding exact fits
  rw [Pad.size,p,Pad.prices] at ticket
  change 95 ≤ (encode 73 pad).length at ticket
  have le := EditBudget.length law.aligned p
  simp only [Gzip.wrap,List.length_append,little_length,sizes.2.1,
    show ({} : Gzip.Header).bytes.length = 10 from by decide +kernel];omega

theorem suffix : Accept .complete 32768 [] last [Align.ten] (Credit.bill []) [] := by
  have opts : Parts .complete [Align.ten] [] := Align.repeats .complete 1
  let bits := encode 0 [Align.ten]
  have yes : last = pack bits := by
    simp [bits,Align.ten,encode,Piece.bits,last,fixedBlock]
  rw [yes]
  exact ⟨List.replicate (padding bits.length) false,[],
    ⟨by simp,⟨trivial,trivial⟩,opts,unpack_pack _⟩,
    by rw [List.length_replicate];exact Nat.mod_lt _ (by decide),.nil _,rfl⟩

theorem source : Gzip.File msg input := by
  have one := Gzip.wrap_spec Gzip.default_valid left.actual.1
  have two := Gzip.wrap_spec Gzip.default_valid suffix.actual.1
  have both := one.file.2.append two.file.2
  rw [List.append_nil] at both
  exact ⟨List.ne_nil_of_length_pos (by rw [sizes.2.2];decide),both⟩

theorem attained :
    ∃ pad, EditBudget.Legal tape 1 pad ∧ EditBudget.actual raw tape pad = 1 ∧
    Gzip.Member msg (Gzip.wrap {} msg (Align.commit (tape++pad)++last)) ∧
    (Gzip.wrap {} msg (Align.commit (tape++pad)++last)).length = 41 := by
  have loc := Patch.located left
  have found : Pad.pick (Align.endAt 0 tape) 1 (Pad.trailing raw tape) = some .tree := by
    have len : (encode 0 tape ++ Pad.expensive).length = 80 := by decide +kernel
    rw [Pad.trailing,Align.position,Align.end_eq,Align.endAt,Nat.zero_add,
      raw,unpack_pack,align_already (by rw [len]),List.drop_left,
      show (encode 0 tape).length = 73 from by decide +kernel,Pad.canonical]
    exact Pad.tight.1
  have fits := Pad.valid loc.padding found
  have legal : Patch.Permitted raw tape 1 1
      (Pad.code (Align.endAt 0 tape) (Pad.trailing raw tape) .tree) :=
    Patch.safe loc (by simp [Patch.policy,found])
  have encoded := Patch.wire left suffix legal
  rw [List.append_nil] at encoded
  have n := Pad.bounded loc.padding found
  refine ⟨_,⟨legal.blocks,legal.limit,legal.boundary⟩,
    (Patch.exactCount loc legal.boundary).1.mpr fits.agrees,
    Gzip.wrap_spec Gzip.default_valid encoded,?_⟩
  have price := bound ⟨legal.blocks,legal.limit,legal.boundary⟩ legal.changes
  dsimp only at n
  have small := sizes.1
  rw [left.length] at small
  simp only [Gzip.wrap,List.length_append,little_length,sizes.2.1,
    show ({} : Gzip.Header).bytes.length = 10 from by decide +kernel] at price ⊢
  omega

end RCompress.Deflate.Allocate.Edge
