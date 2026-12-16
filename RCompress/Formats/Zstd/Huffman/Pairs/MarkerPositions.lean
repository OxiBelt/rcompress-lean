import RCompress.Formats.Zstd.Huffman.Pairs.FourMarkers

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def end1 (n : Nat) := 5+width n
def end2 (n : Nat) := 5+2*width n
def end3 (n : Nat) := 5+3*width n
def end4 (n : Nat) := fourSize n-1

theorem ordered (n : Nat) :
    6 ≤ end1 n ∧ end1 n < end2 n ∧ end2 n < end3 n ∧
      end3 n < end4 n ∧ end4 n < fourSize n := by
  unfold end1 end2 end3 end4 fourSize width size
  omega

def flags (n : Nat) (get : Nat → UInt8) : Bool :=
  flag (chunk n) (get (end1 n)) && flag (chunk n) (get (end2 n)) &&
  flag (chunk n) (get (end3 n)) && flag (lastCount n) (get (end4 n))

def atList (raw : Bytes) (i : Nat) := raw[i]?.getD 0

theorem atCut (before lane after : Bytes) {i : Nat} (live : 0 < lane.length)
    (last : i+1 = before.length+lane.length) :
    atList (before ++ (lane ++ after)) i = lane.getLast?.getD 0 := by
  rw [atList,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
    List.getLast?_eq_getElem?,show i-before.length = lane.length-1 by omega]

theorem offsets {n : Nat} {raw u v s t : Bytes} (p : Split n raw u v s t) :
    flags n (atList raw) =
      (endFlag (chunk n) u && endFlag (chunk n) v && endFlag (chunk n) s &&
        endFlag (lastCount n) t) := by
  have pos : 0 < width n := Nat.zero_lt_succ _
  have last : 0 < size (lastCount n) := Nat.zero_lt_succ _
  have x := atCut (jump n) u (v ++ (s ++ t)) (i := end1 n) (by rw [p.first];omega)
    (by rw [jump_length,p.first,end1];omega)
  have y := atCut (jump n ++ u) v (s ++ t) (i := end2 n) (by rw [p.second];omega)
    (by rw [List.length_append,jump_length,p.first,p.second,end2];omega)
  have z := atCut (jump n ++ u ++ v) s t (i := end3 n) (by rw [p.third];omega)
    (by simp only [List.length_append,jump_length,p.first,p.second,p.third,end3];omega)
  have w := atCut (jump n ++ u ++ v ++ s) t [] (i := end4 n) (by rw [p.fourth];omega)
    (by simp only [List.length_append,jump_length,p.first,p.second,p.third,p.fourth,
      end4,fourSize];omega)
  simp only [List.append_nil,List.append_assoc] at y z w
  rw [flags,p.ordered,x,y,z,w]
  rfl

end RCompress.Zstd.Huffman.Pairs
