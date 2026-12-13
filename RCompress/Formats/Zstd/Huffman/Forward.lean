import RCompress.Formats.Zstd.ReverseSink
import RCompress.Prefix.Numerals
import RCompress.Algorithms.LiteralPreview

namespace RCompress.Zstd.Huffman.Forward
open Wire PrefixCode Literals

def table (b : Book) := Numerals.compile b.widths b.depth

def field (t : Array Reservoir) (x : UInt8) := Numerals.lookup t x.toNat

def push (t : Array Reservoir) (s : Descending) (x : UInt8) := s.prepend (field t x)

def emit (t : Array Reservoir) (phase : Nat) (xs : Bytes) :=
  (xs.foldl (push t) (Descending.start phase)).output

variable {b : Book} {s : Descending} {xs : Bytes}

theorem step (b : Book) (x : UInt8) (ready : s.Ready) :
    (push (table b) s x).Ready ∧
    (push (table b) s x).bits = (b.alphabet.word x.toNat).reverse ++ s.bits := by
  obtain ⟨valid,_,word⟩ := Numerals.full b.ok x.toNat
  obtain ⟨r,eq,_⟩ := Descending.prepend_ok ready valid
  rw [word] at eq
  exact ⟨r,eq⟩

theorem capacity (depth : b.depth ≤ 11) (x : UInt8) (ready : s.Ready) :
    ((field (table b) x).join s.rest).size ≤ 18 ∧
    (push (table b) s x).output.length - s.output.length ≤ 2 := by
  obtain ⟨valid,len,_⟩ := Numerals.full b.ok x.toNat
  apply Descending.capacity ready valid (w := 11)
  rw [len]
  by_cases pos : 0 < width b.widths x.toNat
  · exact Nat.le_trans ((width_spec pos).depth_le b.ok) depth
  · omega

theorem loop (b : Book) (xs : Bytes) (ready : s.Ready) :
    (xs.foldl (push (table b)) s).Ready ∧
    (xs.foldl (push (table b)) s).bits = (spell b.alphabet xs).reverse ++ s.bits := by
  induction xs generalizing s with
  | nil => exact ⟨ready,rfl⟩
  | cons x xs ih =>
    obtain ⟨ok,eq⟩ := step b x ready
    obtain ⟨done,result⟩ := ih ok
    refine ⟨done,?_⟩
    rw [List.foldl_cons,result,eq]
    simp only [spell,List.flatMap_cons,List.reverse_append,List.append_assoc]

theorem emit_eq {phase : Nat} (same : phase%8 = bodyBits b xs%8) :
    emit (table b) phase xs = writeStream b.alphabet xs := by
  rw [emit,Descending.phase same]
  have result := loop b xs (Descending.initial (bodyBits b xs)).1
  exact (Descending.complete result.1 result.2).2

def corner : Book := ⟨[1,2,3,4,5,6,7,8,9,10,11,11],11,by decide +kernel⟩

theorem eighteen :
    let data : Bytes := [10,5]
    let start := Descending.start (bodyBits corner data)
    let first := field (table corner) 10
    (first.join start.rest).size = 18 ∧
    (start.prepend first).output.length - start.output.length = 2 := by
  dsimp only [bodyBits,Training.bits]
  decide +kernel

end RCompress.Zstd.Huffman.Forward
