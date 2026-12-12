import RCompress.Formats.Shared.Padding

namespace RCompress.Shared
open Wire Brotli Uniform Split

variable {d n : Nat}

theorem Padded.one_bound (d : Nat) (b : UInt8) :
    (Padded.raw d 1 b).length ≤ 82 + 4*extra (d+1) +
      (tailOf (One.q d)).length + One.p.bits (One.tag d) := by
  have len := Duo.wire_size b (tagOf (One.q d)) (tagOf (fillCommand 1))
    (One.tag d) (One.tag d) (tailOf (One.q d)) (tailOf (fillCommand 1)) (One.payload d) []
  change (Padded.control d 1 b ++ Padded.data d 1).length = _ at len
  have head : (finalHeader (d+1)).length = 20 + 4*extra (d+1) := by
    simp [finalHeader];omega
  rw [Padded.raw,List.length_append,List.length_singleton,List.length_append,head,len,
    show (tailOf (fillCommand 1)).length = 0 from rfl,One.payload,low_length,List.length_nil,
    ite_eq_left (rfl : One.tag d = One.tag d)]
  split <;> omega

theorem Padded.improvement (dict : LZ.Buffer) (d : Nat) :
    (Padded.emit d 1 (byteAt dict d)).length + 1 ≤ (withByte dict d).length := by
  have one := Padded.one_bound d (byteAt dict d)
  have diff := Fused.nibble_sum d 1
  rw [show extra 1 = 0 from rfl] at diff
  rw [Padded.emit,pack_length,withByte,pack_length,List.length_append,List.length_append,
    Fused.one_size,rawBlocks]
  simp only [List.cons_ne_nil,↓reduceIte,List.take_succ_cons,List.take_nil,List.drop_succ_cons,
    List.drop_nil,rawBlock,List.length_append,raw_length,List.length_replicate,unpack_length,
    List.length_cons,List.length_nil]
  rw [rawBlocks]
  simp only [↓reduceIte,stop,List.length_cons,List.length_nil]
  omega

def encode (dict : LZ.Buffer) (d n : Nat) :=
  if 2 ≤ d ∧ n = d+1 then Padded.emit d 1 (byteAt dict d)
  else Fused.portable dict d n

theorem stream_spec (ctx : ContextTables) (src : Sources)
    (pos : 0 < d) (inside : d ≤ src.lz.size) (cap : d ≤ 16777200)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Stream ctx src true (encode src.lz d n) (LZ.periodic src.lz.toList d n) := by
  rw [encode]
  split
  next one =>
    obtain ⟨le,rfl⟩ := one
    rw [← byte_eq _ pos inside]
    exact Padded.spec ctx src _ le inside (by decide) hi
  next => exact Fused.portable_spec ctx src pos inside cap lo hi

theorem size (dict : LZ.Buffer) (pos : 0 < d) (cap : d ≤ 16777200)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    (encode dict d n).length ≤ 22 ∧
    (encode dict d n).length ≤ (Fused.portable dict d n).length ∧
    (encode dict d n).length ≤ (Split.encode dict d n).length := by
  have bound := Fused.bounds dict pos cap lo hi
  have le : (encode dict d n).length ≤ (Fused.portable dict d n).length := by
    rw [encode]
    split
    next one =>
      obtain ⟨le,rfl⟩ := one
      rw [Fused.portable,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]
      have := Padded.improvement dict d
      omega
    next => exact Nat.le_refl _
  exact ⟨Nat.le_trans le bound.1,le,Nat.le_trans le bound.2⟩

theorem roundtrip (s : Standard) {f : File} {large : Bool} (ok : f.Valid large)
    (pos : 0 < d) (inside : d ≤ f.lz.length) (cap : d ≤ 16777200)
    (lo : 2 ≤ n) (hi : n ≤ 16777216) :
    Shared.decompress s large f.put n (encode f.lz.toArray d n) =
      some (LZ.periodic f.lz d n) := by
  rw [via_file _ ok]
  have proof := stream_spec s.context (f.compile s) pos
    (by simpa [File.compile] using inside) cap lo hi
  exact decode_iff.mpr ⟨by simp,by simpa [File.compile] using proof⟩

end RCompress.Shared
