import RCompress.Formats.Zstd.Plain

/-!
A streaming-compatible unknown-size frame. Choose the smaller of raw
and RLE at fixed boundaries. The proof makes no global segmentation or
entropy-coding claim.
-/
namespace RCompress.Zstd
open Wire

def plainHeader : RawHeader := ⟨⟨0,false,false,false,0⟩,56,0,0⟩

theorem plain_header_valid : plainHeader.Valid := by
  unfold RawHeader.Valid Descriptor.Valid
  decide +kernel

theorem plain_header_meaning : plainHeader.meaning = ⟨131072,0,none,false⟩ := by decide +kernel

theorem plain_http : httpHeader plainHeader.meaning := by
  rw [plain_header_meaning]
  unfold httpHeader httpMax
  decide

def selectBlock (last : Bool) (xs : Bytes) : Block :=
  if 1 < xs.length ∧ xs = List.replicate xs.length (xs.headD 0) then
    ⟨last,1,xs.length,[xs.headD 0]⟩
  else ⟨last,0,xs.length,xs⟩

@[simp] theorem select_last (last : Bool) (xs : Bytes) : (selectBlock last xs).last = last := by
  unfold selectBlock
  split <;> rfl

theorem select_valid {xs : Bytes} (last : Bool) (le : xs.length ≤ 131072) :
    Block.Valid 131072 (selectBlock last xs) := by
  unfold selectBlock
  split <;> simp [Block.Valid, Block.extent, blockLimit, le]

theorem select_plain (last : Bool) (xs : Bytes) : Plain (selectBlock last xs) xs := by
  unfold selectBlock
  split
  next hit =>
    conv => rhs; rw [hit.2]
    exact .rle ..
  next => exact .raw ..

theorem select_no_larger (last : Bool) (xs : Bytes) :
    (selectBlock last xs).bytes.length ≤ 3 + xs.length := by
  rw [Block.length]
  unfold selectBlock
  split <;> simp <;> omega

theorem select_min {xs : Bytes} {b : Block} (ok : Plain b xs) (last : Bool) :
    (selectBlock last xs).bytes.length ≤ b.bytes.length := by
  cases ok with
  | raw flag xs => rw [Block.length (⟨flag,0,xs.length,xs⟩)]; exact select_no_larger ..
  | rle flag n x =>
    rw [Block.length, Block.length]
    by_cases len : 1 < n
    · have hn : n ≠ 0 := by omega
      cases n with
      | zero => contradiction
      | succ n => simp [selectBlock, List.replicate_succ, len]
    · simp only [selectBlock]
      split <;> simp <;> omega

def encodeChunks (xs : Bytes) : Bytes :=
  if xs.length ≤ 131072 then (selectBlock true xs).bytes
  else (selectBlock false (xs.take 131072)).bytes ++ encodeChunks (xs.drop 131072)
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem chunks_valid (xs : Bytes) :
    ∃ bs, BlockStream 131072 bs (encodeChunks xs) ∧ Joined Plain bs xs := by
  rw [encodeChunks]
  split
  next le =>
    exact ⟨_, .last (Block.shape_iff.mpr ⟨select_valid true le,rfl⟩) (select_last ..),
      by simpa using Joined.cons (select_plain true xs) Joined.nil⟩
  next gt =>
    obtain ⟨bs, blocks, tail⟩ := chunks_valid (xs.drop 131072)
    have bound : (xs.take 131072).length ≤ 131072 := by rw [List.length_take]; omega
    refine ⟨_, .more (Block.shape_iff.mpr ⟨select_valid false bound,rfl⟩) (select_last ..) blocks,
      ?_⟩
    have combined := Joined.cons (select_plain false (xs.take 131072)) tail
    rwa [List.take_append_drop] at combined
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

def encodePlain (xs : Bytes) := plainHeader.bytes ++ encodeChunks xs

theorem plain_sound {cap : Nat} (enough : 131072 ≤ cap) (xs : Bytes) :
    PlainStream cap (encodePlain xs) xs := by
  obtain ⟨bs, blocks, out⟩ := chunks_valid xs
  have head : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have spec := FrameSpec.standard head blocks (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at spec
  have result := PlainFrame.data (h := ⟨131072,0,none,false⟩) enough rfl rfl out (.inl rfl)
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) spec.progress),
    [.standard ⟨131072,0,none,false⟩ bs none], ?_, ?_⟩
  · simpa [encodePlain] using Series.cons spec Series.empty
  · simpa using Joined.cons result Joined.nil

theorem plain_roundtrip {cap k : Nat} {xs : Bytes} (window : 131072 ≤ cap) (le : xs.length ≤ k) :
    decodePlain cap k (encodePlain xs) = some xs :=
  (plain_stream_exact cap ..).mpr ⟨plain_sound window xs, le⟩

theorem chunks_bound (xs : Bytes) :
    (encodeChunks xs).length ≤ xs.length + 3 * max 1 ((xs.length + 131071) / 131072) := by
  rw [encodeChunks]
  split
  next small =>
    have := select_no_larger true xs
    omega
  next big =>
    have le := chunks_bound (xs.drop 131072)
    have first := select_no_larger false (xs.take 131072)
    rw [List.length_drop] at le
    rw [List.length_take] at first
    rw [List.length_append]
    omega
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

end RCompress.Zstd
