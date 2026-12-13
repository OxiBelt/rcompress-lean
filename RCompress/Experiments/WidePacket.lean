import RCompress.Experiments.WideSlots
import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.FSE.Wide
open Wire

def tables (t : Table) : Seq.Tables := ⟨Table.rle 0,t,Table.rle 0⟩
def q := Sequence.mk 0 1 3

def tag (b : Nat) := build 5 (weights b)

theorem value (code : Nat) : Seq.Values ⟨0,code,0⟩ ⟨0,2^code,3⟩ (high code 0) := by
  obtain ⟨a,ok,eq⟩ := Seq.values_exact.mp (Seq.representable code)
  rw [List.append_nil] at eq;exact eq.symm ▸ ok

theorem spelled {t : Table} {i code : Nat} (valid : i < 2^t.log) (cell : Seq.Carries t i code) :
    Seq.Payload (tables t) 1 [⟨0,2^code,3⟩] (Reverse.finish (high t.log i ++ high code 0)) := by
  have start : Seq.Initial (tables t) ⟨0,i,0⟩ (high t.log i) := by
    apply Seq.initial_encoding.mpr
    exact ⟨⟨Nat.zero_lt_succ _,valid,Nat.zero_lt_succ _⟩,by simp [Seq.initBits,tables,Table.rle,high,low]⟩
  have labels : Seq.Active (tables t) ⟨0,i,0⟩ ⟨0,code,0⟩ := ⟨⟨_,rfl⟩,cell,⟨_,rfl⟩⟩
  exact ⟨rfl,_,_,_,start,.last labels (value code),rfl⟩

theorem highest {b : Nat} (ok : 2 ≤ b) :
    Seq.decodePayload (tables (tag b)) 1
      (Reverse.finish (high 5 31 ++ high (rareID b) 0)) =
      some [⟨0,2^(rareID b),3⟩] :=
  Seq.payload_exact.mpr (spelled (by change 31 < 2^5;decide) (slots ok).2)

def seed := tables (Table.rle 0)
def seedSection : Bytes := [1,84,0,0,0,1]

theorem rle : Seq.Section none [q] (some seed) seedSection := by
  have hdr : Seq.TablesSpec none seed [84,0,0,0] :=
    .tables (l := 1) (o := 1) (m := 1) (flags := [84]) (a := [0]) (b := [0]) (c := [0])
      (by unfold Seq.Modes LEField;decide +kernel)
      (.rle (by decide) ⟨rfl,rfl⟩) (.rle (by decide) ⟨rfl,rfl⟩) (.rle (by decide) ⟨rfl,rfl⟩)
  have game : Seq.Payload seed 1 [q] [1] := by
    have test := spelled (t := Table.rle 0) (code := 0) (i := 0) (by decide) ⟨_,rfl⟩
    rw [show Reverse.finish (high (Table.rle 0).log 0 ++ high 0 0) = [1] by decide +kernel] at test
    exact test
  exact .some (by decide) (.small (x := 1) (b := [1]) (by decide) ⟨rfl,rfl⟩) hdr game

def sectionBytes (b : Nat) : Bytes := [1] ++ ([236] ++ bytes b) ++ [32]

theorem normalized {b : Nat} (lo : 2 ≤ b) :
    Seq.Section (some seed) [q] (some (tables (tag b))) (sectionBytes b) := by
  have hdr : Seq.TablesSpec (some seed) (tables (tag b)) ([236] ++ bytes b) := by
    have mode : Seq.Modes 3 2 3 [236] := by unfold Seq.Modes LEField;decide +kernel
    simpa only [List.append_nil,tables,tag,description] using Seq.TablesSpec.tables (prior := some seed) mode
      (Seq.ColumnSpec.keep (config := Seq.ll) (t := Table.rle 0) rfl)
      (Seq.ColumnSpec.normalized (config := Seq.ofc) (.inl rfl) (model lo))
      (Seq.ColumnSpec.keep (config := Seq.ml) (t := Table.rle 0) rfl)
  have game : Seq.Payload (tables (tag b)) 1 [q] [32] := by
    have test := spelled (by change 0 < 2^5;decide) (slots lo).1
    change Seq.Payload _ 1 _ (Reverse.finish (high 5 0 ++ high 0 0)) at test
    rw [show Reverse.finish (high 5 0 ++ high 0 0) = [32] by decide +kernel] at test
    exact test
  exact .some (by decide) (.small (x := 1) (b := [1]) (by decide) ⟨rfl,rfl⟩) hdr game

end RCompress.Zstd.FSE.Wide
