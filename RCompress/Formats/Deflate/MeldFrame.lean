import RCompress.Formats.Deflate.MeldData

namespace RCompress.Deflate.Collect
open Wire LZ Splice

def opening (fs : List Entry) (level : Nat) := Context.tune (capacity fs) level false

def gzip (fs : List Entry) (raw : Bytes) := Repack.gFrame (summary fs) raw

def zlib (level : Nat) (fs : List Entry) (raw : Bytes) :=
  Inspect.bodyFor (opening fs level) none (summary fs) raw

def Encoded (fs : List Entry) (x raw : Bytes) :=
  ∃ ts, Context.Spells .complete raw ts ∧ Expands limits [] ts x ∧ (Credit.bill ts).reach = capacity fs

variable {fs : List Entry} {x a bs : Bytes} {ps : List Piece} {level : Nat}

theorem mark.encoded (ok : mark ps x (capacity fs)) (live : ps ≠ []) :
    Encoded fs x (output ps) := by
  obtain ⟨ts,parts,exp,limit⟩ := ok
  refine ⟨ts,⟨_,List.replicate (padding (encode 0 ps).length) false,parts.valid live 0,?_,?_⟩,exp,limit⟩
  · rw [List.length_replicate];exact Nat.mod_lt _ (by decide)
  · rw [written,unpack_pack];rfl

theorem Encoded.raw (ok : Encoded fs x bs) : Stream .complete 32768 [] x bs := by
  obtain ⟨_,shape,exp,_⟩ := ok
  exact shape.output.mpr exp

theorem Encoded.minimum (ok : Encoded fs x bs) (level : Nat) :
    let h := opening fs level
    h.Valid ∧ Stream .complete h.window [] x bs ∧
      ∀ z : Zlib.Header, ∀ dict out, Stream .complete z.window dict out bs →
        h.info ≤ z.info ∧ h.window ≤ z.window := by
  have original := ok.raw
  obtain ⟨_,shape,exp,reach⟩ := ok
  rw [opening,← reach]
  exact Context.tuned shape original exp

theorem Encoded.wrappers (ok : Encoded fs x bs) (input : Series fs x a) (level : Nat) :
    Gzip.Member x (gzip fs bs) ∧ Zlib.Stream none x (zlib level fs bs) := by
  obtain ⟨valid,raw,_⟩ := ok.minimum level
  rw [gzip,zlib,input.info]
  exact ⟨Repack.gValid ok.raw,
    Inspect.emitZlib valid (by simp [opening,Context.tune]) raw⟩

@[simp] theorem gzip_size (fs : List Entry) (bs : Bytes) :
    (gzip fs bs).length = bs.length+18 := Repack.gCost ..

@[simp] theorem zlib_size (level : Nat) (fs : List Entry) (bs : Bytes) :
    (zlib level fs bs).length = bs.length+6 := by
  simp [zlib,opening,Inspect.bodyFor,Context.tune,Inspect.preset,Zlib.dictID,Zlib.Header.bytes]

theorem Series.scheduled {q : Align.Quote} (ok : Series fs x a) (live : a ≠ [])
    (mem : q ∈ Align.routes (chunks fs)) :
    ∃ raw, Align.send (chunks fs) q = some raw ∧ Encoded fs x raw ∧ raw.length = q.score.bytes := by
  have ne : chunks fs ≠ [] := by simp [chunks,ok.nonempty live]
  obtain ⟨segments,bill,hit,fee⟩ := Align.realize mem
  have plan := Align.checked .complete hit
  have nonempty := (plan.sound ok.chunked).2 ne
  exact ⟨_,by rw [Align.send,hit];rfl,(ok.laidOut plan).encoded nonempty,
    by rw [(plan.raw ok.chunked ne).2,fee];rfl⟩

end RCompress.Deflate.Collect
