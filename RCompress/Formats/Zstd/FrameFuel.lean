import RCompress.Formats.Zstd.Frames

namespace RCompress.Zstd.Retarget.Archive
open Wire

/-- Upper bound on the number of bytes remaining. It may stay
    at the initial input length for every frame in the series. -/
def readWith (upper : Nat) (xs : Bytes) : Option (Frame × Bytes) := do
  let (tag, afterMagic) ← readLittle 4 xs
  if tag = 0xfd2fb528 then
    let (h, afterHeader) ← readHeader xs
    let (bs, afterBlocks) ← readBlocks h.window (upper / 3) afterHeader
    let (checksum, rest) ← readTrailer h.checksum afterBlocks
    return (.standard h bs checksum, rest)
  else if 0x184d2a50 ≤ tag ∧ tag ≤ 0x184d2a5f then
    let (n, body) ← readLittle 4 afterMagic
    let (payload, rest) ← cut n body
    return (.skip tag payload, rest)
  else none

variable {upper w : Nat} {xs : Bytes}

theorem block_fuel (bound : xs.length ≤ upper) :
    readBlocks w (upper/3) xs = readBlocks w (xs.length/3) xs := by
  apply Option.ext
  rintro ⟨bs,tail⟩
  rw [blocks_iff]
  constructor
  · exact readBlocks_sound
  · rintro ⟨head,valid,rfl⟩
    have := valid.count
    rw [List.length_append] at bound
    exact valid.read (by omega) _

theorem readWith_eq (bound : xs.length ≤ upper) : readWith upper xs = readFrame xs := by
  unfold readWith readFrame
  cases readLittle 4 xs with
  | none => rfl
  | some value =>
    obtain ⟨tag,afterMagic⟩ := value
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    next =>
      cases e : readHeader xs with
      | none => rfl
      | some pair =>
        obtain ⟨h,rest⟩ := pair
        obtain ⟨_,_,rfl⟩ := header_iff.mp e
        rw [List.length_append] at bound
        simp only [Option.bind_some,block_fuel (by omega : rest.length ≤ upper)]
    next => rfl

/-- The number of complete bytes to retain, including the entire
    skippable frame or just the data and trailer of a standard one. -/
def kept : Frame → Nat
  | .skip _ xs => 8 + xs.length
  | .standard _ bs cs =>
    (bs.map fun b => 3+b.payload.length).sum + if cs.isSome then 4 else 0

def keep (f : Frame) (xs : Bytes) : Bytes :=
  match f with
  | .skip .. => xs.take (kept f)
  | .standard .. => ((readHeader xs).map Prod.snd |>.getD []).take (kept f)

theorem block_size {bs : List Block} (wire : BlockStream w bs xs) :
    (bs.map fun b => 3+b.payload.length).sum = xs.length := by
  induction wire with
  | last h _ =>
    obtain ⟨_,rfl⟩ := Block.shape_iff.mp h
    simp [Block.length]
  | more h _ _ ih =>
    obtain ⟨_,rfl⟩ := Block.shape_iff.mp h
    rw [List.map_cons,List.sum_cons,List.length_append,Block.length,ih]

theorem trailer_size {cs flag} (wire : Trailer flag cs xs) :
    (if cs.isSome then 4 else 0) = xs.length := by
  cases flag <;> cases cs <;> simp only [Trailer] at wire
  all_goals first | contradiction | (subst xs; rfl) | exact wire.1.symm

theorem keep_standard {h : Header} {bs cs head body tr}
    (tag : HeaderSpec h head) (wire : BlockStream h.window bs body)
    (trail : Trailer h.checksum cs tr) (tail : Bytes) :
    keep (.standard h bs cs) (head ++ body ++ tr ++ tail) = body ++ tr := by
  have read := (header_iff (bs := head ++ ((body ++ tr) ++ tail))
    (rest := (body ++ tr) ++ tail)).mpr ⟨head,tag,rfl⟩
  rw [keep,kept,block_size wire,trailer_size trail,← List.length_append,
    List.append_assoc head body tr,List.append_assoc head,read,Option.map_some,Option.getD_some]
  exact List.take_left

theorem keep_skip {tag payload} (spec : FrameSpec (.skip tag payload) xs) (tail : Bytes) :
    keep (.skip tag payload) (xs ++ tail) = xs := by
  cases spec with
  | @skip _ _ a b _ _ tagEq len =>
    have n : 8 + payload.length = (a ++ b ++ payload).length := by
      rw [List.length_append,List.length_append,tagEq.1,len.1]
    rw [keep,kept,n,List.take_left]

end RCompress.Zstd.Retarget.Archive
