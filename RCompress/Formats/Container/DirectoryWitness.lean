import RCompress.Formats.Container.DirectoryFill
import RCompress.Formats.Container.DirectoryGaps

namespace RCompress.Container.Stream.Pressure.Fill
open Wire ByteGrammar Varint.Stream.Terminal

def unit : Chunk := ⟨[3],3,.content Store.header [2,0,0] []⟩
def rows (m : Nat) := List.replicate m unit
def pos (n : Nat) := 9+4*later n
def index (n : Nat) : Chunk := ⟨expand 9 n,n,.directory (value n)⟩
def foot (n : Nat) : Footer := ⟨0,pos n⟩
def last (n : Nat) := Chunk.make (.footer (foot n))

def frame (c : Convention) (n : Nat) : Frame :=
  ⟨c.encode true,rows (later n+1)++[index n,last n]⟩

def ending (n : Nat) : Bytes :=
  expand 9 n ++ 9::data n ++ Chunk.put (.footer (foot n))

def wire (c : Convention) (n : Nat) :=
  Frame.signature ++ c.encode true ::
    ((List.replicate (later n+1) head).flatten ++ ending n)

variable {n : Nat}

theorem single : Chunk.parser.accepts unit head := by
  have written := Chunk.written (Store.writable (xs := []) (by decide))
  rw [Gaps.record] at written
  change Chunk.parser.accepts unit (Varint.put 3 ++ [2,0,0]) at written
  rw [Varint.put,ite_eq_left (by decide)] at written
  exact written

theorem directoryChunk (lo : 8 ≤ n) (hi : n < 2^63) :
    Chunk.parser.accepts (index n) (expand 9 n ++ 9::data n) := by
  obtain ⟨ok,len⟩ := directory lo hi
  exact Chunk.parser_iff.mpr ⟨legal (by decide) (by decide) hi,_,.directory ok,
    by rw [List.length_cons,Nat.add_comm] ; exact len,rfl⟩

theorem footer (hi : n < 2^63) : (foot n).Valid := ⟨by change 0 < 2^63;decide,room hi⟩

theorem final (hi : n < 2^63) :
    Chunk.parser.accepts (last n) (Chunk.put (.footer (foot n))) := by
  have good := footer hi
  have h := (Footer.written good).valid.2.2
  exact Chunk.written ⟨good,by rw [Piece.put,List.length_cons];omega⟩

theorem file (c : Convention) (lo : 8 ≤ n) (hi : n < 2^63) :
    (frame c n).WireWord (wire c n) := by
  refine ⟨(c.inverse true).2,_,?_,rfl⟩
  have on : Sequence Chunk.parser [index n,last n] (ending n) := by
    have finalPart : Sequence Chunk.parser [last n] (Chunk.put (.footer (foot n))) :=
      by simpa only [List.append_nil] using Sequence.cons (final hi) .nil
    exact .cons (directoryChunk lo hi) finalPart
  change Sequence Chunk.parser (rows (later n+1)++[index n,last n])
    ((List.replicate (later n+1) head).flatten ++ ending n)
  generalize later n + 1 = m
  induction m with
  | zero => exact on
  | succ m ih =>
    rw [rows,List.replicate_succ,List.cons_append,List.replicate_succ,List.flatten_cons,
      List.append_assoc]
    exact .cons single ih

end RCompress.Container.Stream.Pressure.Fill

namespace RCompress.Container.Stream.Pressure.Fill
open Wire ByteGrammar Varint.Stream.Terminal

variable {n : Nat}

theorem counts (i m : Nat) : endOffset i (rows m) = i + 4*m := by
  simp only [endOffset,rows,List.map_replicate,List.sum_replicate_nat,show unit.size = 4 from rfl]
  omega

theorem dimensions (n : Nat) : (index n).lengthField.length = 9 ∧
    (index n).size = 9+n ∧ endOffset 5 (rows (later n+1)) = pos n := by
  rw [index,Chunk.size,counts,pos]
  simp only [extent]
  exact ⟨trivial,trivial,by omega⟩

theorem limit (lo : 8 ≤ n) (hi : n < 2^63) :
    (last n).payloadSize ≤ n ∧ (last n).payloadSize ≤ 4*(later n+1)+1 := by
  have h := room hi
  have w := Varint.bound (Varint.accepts_put (show pos n < 2^63 from h))
  have eq : (last n).payloadSize = 2+(Varint.put (pos n)).length := by
    change (10::(foot n).put).length = _
    rw [List.length_cons,Footer.put,foot,List.length_append,List.length_reverse,List.length_reverse]
    have one : (Varint.put 0).length = 1 := by rw [Varint.put,ite_eq_left (by decide)];rfl
    simp only [one]
    omega
  by_cases small : later n ≤ 1
  · have le : (Varint.put (pos n)).length ≤ 1 :=
      Varint.size_iff.mpr ⟨by decide,by unfold pos;omega⟩
    omega
  · unfold later at *
    omega

theorem admitted (c : Convention) (lo : 8 ≤ n) (hi : n < 2^63) :
    Admitted n (frame c n).chunks := by
  rw [Admitted,frame]
  simp only [List.forall_mem_append,List.forall_mem_cons]
  exact ⟨fun a mem => by rw [List.eq_of_mem_replicate mem];change 3 ≤ n;omega,
    Nat.le_refl _,(limit lo hi).1,by simp⟩

theorem located (c : Convention) (n : Nat) :
    (frame c n).entries =
      locate 5 (rows (later n+1)) ++
      [⟨pos n,index n⟩,⟨pos n+(9+n),last n⟩] := by
  rw [Frame.entries,offsets_eq,frame]
  simp only [locate_append,(dimensions n).2.2,locate,(dimensions n).2.1]

end RCompress.Container.Stream.Pressure.Fill
