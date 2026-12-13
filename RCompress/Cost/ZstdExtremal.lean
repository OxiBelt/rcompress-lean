import RCompress.Cost.ZstdExpansion

namespace RCompress.Zstd.Expansion
open Wire

def fill (last : Bool) : Block := ⟨last,1,131072,[0]⟩
def gap : Block := ⟨false,0,0,[]⟩

def runs : Nat → List Block
  | 0 => [fill true]
  | n+1 => fill false :: runs n

def encoded (bs : List Block) := bs.flatMap Block.bytes

theorem fill_shape (last : Bool) : Block.Shape 131072 (fill last) (fill last).bytes :=
  Block.shape_iff.mpr ⟨by simp [Block.Valid,fill,Block.extent,blockLimit],rfl⟩

theorem repeated (n : Nat) :
    BlockStream 131072 (runs n) (encoded (runs n)) ∧
    (encoded (runs n)).length = 4*(n+1) ∧
    Joined Plain (runs n) (List.replicate (131072*(n+1)) 0) := by
  induction n with
  | zero =>
    have ok : Joined Plain [fill true] (List.replicate 131072 0 ++ []) :=
      .cons (.rle ..) .nil
    rw [List.append_nil] at ok
    refine ⟨?_,by decide +kernel,ok⟩
    simpa [runs,encoded] using BlockStream.last (fill_shape true) rfl
  | succ n ih =>
    rw [runs]
    refine ⟨.more (fill_shape false) rfl ih.1,?_,?_⟩
    · change ((fill false).bytes ++ encoded (runs n)).length = _
      rw [List.length_append,Block.length,ih.2.1]
      simp [fill];omega
    · rw [Nat.mul_succ,Nat.add_comm _ 131072,← List.replicate_append_replicate]
      exact .cons (.rle ..) ih.2.2

def sizedHeader (r : Nat) : RawHeader :=
  {plainHeader with desc := {plainHeader.desc with dict := if r < 3 then r else 0}}

theorem header_ok {r : Nat} (small : r < 4) :
    HeaderSpec ⟨131072,0,none,false⟩ (sizedHeader r).bytes ∧
      (sizedHeader r).bytes.length = 6 + if r < 3 then r else 0 := by
  have which : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  refine ⟨header_shape.mpr ⟨sizedHeader r,?_,?_,rfl⟩,?_⟩
  · rcases which with rfl|rfl|rfl|rfl <;>
      unfold RawHeader.Valid Descriptor.Valid <;> decide +kernel
  · rcases which with rfl|rfl|rfl|rfl <;> decide +kernel
  · rcases which with rfl|rfl|rfl|rfl <;> decide +kernel

def pieces (n r : Nat) := if r = 3 then gap :: runs n else runs n

theorem gap_cons {bs : List Block} {ys : Bytes} (valid : Joined Plain bs ys) :
    Joined Plain (gap::bs) ys := Joined.cons (Plain.raw false []) valid

theorem contents (n r : Nat) :
    BlockStream 131072 (pieces n r) (encoded (pieces n r)) ∧
    (encoded (pieces n r)).length = 4*(n+1) + (if r = 3 then 3 else 0) ∧
    Joined Plain (pieces n r) (List.replicate (131072*(n+1)) 0) := by
  have base := repeated n
  rw [pieces];split
  · have g : Block.Shape 131072 gap gap.bytes :=
      Block.shape_iff.mpr ⟨by simp [gap,Block.Valid,blockLimit,Block.extent],rfl⟩
    refine ⟨.more g rfl base.1,?_,?_⟩
    · change (gap.bytes ++ encoded (runs n)).length = _
      rw [List.length_append,Block.length,base.2.1];simp [gap,Nat.add_comm]
    · exact gap_cons base.2.2
  · exact ⟨base.1,base.2.1,base.2.2⟩

def large (n r : Nat) := (sizedHeader r).bytes ++ encoded (pieces n r)

theorem standard (n : Nat) {r : Nat} (small : r < 4) :
    (large n r).length = 10+4*n+r ∧
    Stream http (large n r) (List.replicate (131072*(n+1)) 0) := by
  obtain ⟨tag,len⟩ := header_ok small
  obtain ⟨grammar,count,plain⟩ := contents n r
  have wire := FrameSpec.standard tag grammar (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at wire
  have sem := FrameOutput.standard (p := http) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide) rfl (plain_blocks grammar plain [] noTracks)
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  constructor
  · rw [large,List.length_append,len,count];split <;> split <;> omega
  · refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) wire.progress),
      [.standard ⟨131072,0,none,false⟩ (pieces n r) none],?_,?_⟩
    · simpa [large] using Series.cons wire Series.empty
    · simpa only [List.append_nil] using Joined.cons sem Joined.nil

def emptySkip := little 4 0x184d2a50 ++ little 4 0

theorem eight : emptySkip.length = 8 ∧ Stream http emptySkip [] := by
  have spec : FrameSpec (.skip 0x184d2a50 []) emptySkip := by
    have make := FrameSpec.skip (payload := []) (tag := 0x184d2a50) (by decide) (by decide)
      (leField_iff.mpr ⟨by decide,rfl⟩) (leField_iff.mpr ⟨by decide,rfl⟩)
    simpa [emptySkip] using make
  have len : emptySkip.length = 8 := by simp [emptySkip]
  refine ⟨len,List.ne_nil_of_length_pos (by omega),[.skip 0x184d2a50 []],?_,?_⟩
  · simpa using Series.cons spec Series.empty
  · exact Joined.cons (FrameOutput.skip ..) .nil

def witness (n : Nat) :=
  if n = 8 then emptySkip
  else if n = 9 then encodePlain []
  else large ((n-10)/4) ((n-10)%4)

def maximum (n : Nat) := 131072*((n-6)/4)

/-- Under the HTTP cap the exact output envelope is attained at every
    input length at which a series can be accepted. -/
theorem sharp {n : Nat} (enough : 8 ≤ n) :
    (witness n).length = n ∧ Stream http (witness n) (List.replicate (maximum n) 0) := by
  rw [witness]
  split
  next eq => subst n;exact eight
  next other =>
    split
    next eq => subst n;exact ⟨by decide +kernel,encodePlain_http []⟩
    next =>
      have val := standard ((n-10)/4) (Nat.mod_lt (n-10) (by decide : 0 < 4))
      have len : maximum n = 131072*((n-10)/4+1) := by unfold maximum;omega
      rw [len]
      exact ⟨val.1.trans (by omega),val.2⟩

theorem minimum {p : Policy} {xs out : Bytes} (ok : Stream p xs out) : 8 ≤ xs.length := by
  obtain ⟨ne,fs,series,_⟩ := ok
  cases series with
  | empty => contradiction
  | cons one _ => have := one.progress;rw [List.length_append];omega

theorem fits {n : Nat} (enough : 8 ≤ n) (k : Nat) :
    (decode http k (witness n)).isSome = true ↔ maximum n ≤ k := by
  have accepted := (sharp enough).2
  constructor
  · intro yes
    obtain ⟨out,got⟩ := Option.isSome_iff_exists.mp yes
    have limit := (decode_iff http ..).mp got
    let high := max k (maximum n)
    have first : decode http high (witness n) = some out :=
      (decode_iff http ..).mpr ⟨limit.1,Nat.le_trans limit.2 (Nat.le_max_left ..)⟩
    have second : decode http high (witness n) = some (List.replicate (maximum n) 0) :=
      (decode_iff http ..).mpr ⟨accepted,by rw [List.length_replicate];exact Nat.le_max_right ..⟩
    rw [second] at first
    have len := limit.2
    rw [← Option.some.inj first,List.length_replicate] at len;exact len
  · intro le
    exact Option.isSome_iff_exists.mpr ⟨_,(decode_iff http ..).mpr
      ⟨accepted,by rw [List.length_replicate];exact le⟩⟩

end RCompress.Zstd.Expansion
