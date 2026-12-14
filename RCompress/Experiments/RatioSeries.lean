import RCompress.Experiments.RatioRuns

namespace RCompress.Zstd.Compact.Ratio
open Seq.Count

def settings : Header := ⟨131072,0,none,false⟩

def Legal (b : Block) := Block.Valid 131072 b

theorem repeat_shape (block : Bool → Block) (valid : ∀ last, Legal (block last))
    (flags : ∀ last, (block last).last = last) (n : Nat) :
    BlockStream 131072 (copies block n) (body (copies block n)) := by
  induction n with
  | zero =>
    have items : copies block 0 = [block true] := rfl
    rw [items]
    have yes := BlockStream.last (Block.shape_iff.mpr ⟨valid true,rfl⟩) (flags true)
    simpa only [body,List.flatMap_cons,List.flatMap_nil,List.append_nil] using yes
  | succ n ih =>
    rw [advance]
    exact .more (Block.shape_iff.mpr ⟨valid false,rfl⟩) (flags false) ih

theorem ordinary_wire (n : Nat) : BlockStream 131072 (standard n) (body (standard n)) := by
  have one : Legal history := by unfold Legal Block.Valid;decide
  have two : Legal (start false) := by unfold Legal Block.Valid;decide
  have three (f : Bool) : Legal (againBlock f) := by cases f <;> unfold Legal Block.Valid <;> decide
  exact .more (Block.shape_iff.mpr ⟨one,rfl⟩) rfl (.more (Block.shape_iff.mpr ⟨two,rfl⟩)
    rfl (repeat_shape againBlock three (fun _ => rfl) n))

theorem silent_wire (n : Nat) : BlockStream 131072 (numeric n) (body (numeric n)) :=
  repeat_shape silent (by intro f;cases f <;> unfold Legal Block.Valid <;> decide)
    (fun _ => rfl) n

theorem wire {bs : List Block} (ok : BlockStream 131072 bs (body bs)) :
    FrameSpec (.standard settings bs none) (input bs) := by
  have lead : HeaderSpec settings plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have f := FrameSpec.standard lead ok (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at f
  exact f

theorem accepted {bs : List Block} {p : Rule} {t : Tracks} {out : Bytes}
    (ok : BlockStream 131072 bs (body bs)) (exec : Execution p ctx noTracks [] bs out t) :
    Accepts p http (input bs) out := by
  have spec := wire ok
  have data : Output p http (.standard settings bs none) out :=
    .standard (d := emptyDictionary) (by decide) rfl exec (Or.inl rfl) (Or.inl ⟨rfl,rfl⟩)
  exact ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) spec.progress),[_],
    by simpa using Series.cons spec Series.empty,by simpa using Joined.cons data Joined.nil⟩

theorem decoded (n : Nat) :
    decode http (10+3*n) (input (standard n)) = some (zeros (10+3*n)) := by
  obtain ⟨_,exec⟩ := full n
  exact (decode_iff http ..).mpr ⟨Compact.standard.mp (accepted (ordinary_wire n) exec),by simp [zeros]⟩

theorem decoded_numeric (n : Nat) :
    decodeWith .numeric http 0 (input (numeric n)) = some [] :=
  decode_with.mpr ⟨accepted (silent_wire n) (blank n []),Nat.zero_le _⟩

end RCompress.Zstd.Compact.Ratio
