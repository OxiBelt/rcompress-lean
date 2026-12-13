import RCompress.Formats.Zstd.LiteralEncode
import RCompress.Experiments.WidePacket

namespace RCompress.Zstd.FSE.Wide
open Wire

def context : Context := ⟨131072,[],.rfc⟩
def seedData : Bytes := [90,90,90,90]
def triple : Bytes := [90,90,90]
def initialBlock : Block := ⟨false,0,4,seedData⟩
def setup : Block := ⟨false,2,7,[0]++seedSection⟩
def final (b : Nat) : Block := ⟨true,2,4+b,[0]++sectionBytes b⟩
def boot : Tracks := ⟨⟨4,1,8⟩,none,some seed⟩
def endState (b : Nat) : Tracks := ⟨initial,none,some (tables (tag b))⟩

def wire (b : Nat) := plainHeader.bytes ++
  (initialBlock.bytes ++ (setup.bytes ++ (final b).bytes))
def source := seedData ++ (triple ++ triple)

variable {b : Nat}

theorem zeroLiterals : Literals.Section none [] none [0] := by
  have ok := Literals.store_spec none (by decide : ([] : Bytes).length ≤ 131072)
  rw [show Literals.store [] = [0] by decide +kernel] at ok;exact ok

theorem first : Part context noTracks seedData setup triple boot := by
  have runs : Executes context initial seedData [] [q] triple ⟨4,1,8⟩ :=
    (execute_iff (k := 3) |>.mp (by decide +kernel)).1
  exact .coded rfl rfl zeroLiterals rle runs (by decide)

theorem next (lo : 2 ≤ b) :
    Part context boot (seedData++triple) (final b) triple (endState b) := by
  have runs : Executes context ⟨4,1,8⟩ (seedData++triple) [] [q] triple initial :=
    (execute_iff (k := 3) |>.mp (by decide +kernel)).1
  exact .coded rfl rfl zeroLiterals (normalized lo) runs (by decide)

theorem blockSize (lo : 2 ≤ b) : (final b).payload.length = 4+b := by
  simp only [final,sectionBytes,List.length_append,List.length_singleton,(sizes lo).1];omega

def blocks (b : Nat) := [initialBlock,setup,final b]
def data (b : Nat) := initialBlock.bytes ++ (setup.bytes ++ (final b).bytes)

theorem stream (lo : 2 ≤ b) (hi : b ≤ 131068) : BlockStream 131072 (blocks b) (data b) := by
  have one : initialBlock.Valid 131072 := by unfold Block.Valid;decide
  have two : setup.Valid 131072 := by unfold Block.Valid;decide
  have three : (final b).Valid 131072 := by
    rw [Block.Valid,blockSize lo]
    change 2 < 3 ∧ 4+b ≤ 131072 ∧ 4+b = 4+b ∧ 4+b ≤ 131072;omega
  exact .more (Block.shape_iff.mpr ⟨one,rfl⟩) rfl (.more (Block.shape_iff.mpr ⟨two,rfl⟩) rfl
    (.last (Block.shape_iff.mpr ⟨three,rfl⟩) rfl))

theorem decoded (lo : 2 ≤ b) :
    Decoded context noTracks [] (blocks b) source (endState b) :=
  .cons (.raw (.raw false seedData) (by decide)) (.cons first (.cons (next lo) (.nil ..)))

theorem valid (lo : 2 ≤ b) (hi : b ≤ 131068) : Stream http (wire b) source := by
  have head : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have sound := FrameSpec.standard head (stream lo hi) (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at sound
  have sem := FrameOutput.standard (p := http) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide) rfl (decoded lo) (.inl rfl) (.inl ⟨rfl,rfl⟩)
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) sound.progress),
    [.standard ⟨131072,0,none,false⟩ (blocks b) none],?_,?_⟩
  · simpa only [wire,data,List.append_nil] using Series.cons sound Series.empty
  · simpa only [List.append_nil] using Joined.cons sem Joined.nil

theorem size (lo : 2 ≤ b) : (wire b).length = b+30 := by
  rw [wire,List.length_append,List.length_append,List.length_append,Block.length,Block.length,
    Block.length,blockSize lo,show plainHeader.bytes.length = 6 by decide +kernel]
  change 6+(3+4+(3+7+(3+(4+b)))) = _;omega

end RCompress.Zstd.FSE.Wide
