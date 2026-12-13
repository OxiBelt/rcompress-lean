import RCompress.Algorithms.CutTable
import RCompress.Formats.Deflate.PieceWriter

namespace RCompress.Deflate.Split
open Wire

inductive Chain : Bytes → List Piece → Bytes → Prop where
  | empty {h} : Chain h [] []
  | next {h x y p ps} : Valid h x p → Chain (h ++ x) ps y → Chain h (p::ps) (x++y)

def position (i : Nat) (ps : List Piece) := ps.foldl (fun n p => advance p n) i

def write (s : Writer) : List Piece → Writer
  | [] => s
  | p::ps => write (put s ps.isEmpty p) ps

def serialize (ps : List Piece) := (write {} ps).finish

variable {h xs ys : Bytes} {ps : List Piece} {p : Piece} {s : Writer}

theorem Chain.snoc (ok : Chain h ps xs) (last : Valid (h++xs) ys p) :
    Chain h (ps++[p]) (xs++ys) := by
  induction ok with
  | empty =>
    rw [List.append_nil] at last
    simpa using Chain.next last .empty
  | next head _ ih =>
    rw [List.cons_append,List.append_assoc]
    rw [← List.append_assoc] at last
    exact .next head (ih last)

theorem written (ok : Chain h ps xs) (live : ps ≠ []) (initial : Writer.Limited 64 s) :
    let t := write s ps
    Writer.Limited 64 t ∧ t.bits.length = position s.bits.length ps ∧
      ∃ bs, t.bits = s.bits ++ bs ∧ StreamBits .complete 32768 s.bits.length h xs bs := by
  induction ok generalizing s with
  | empty => contradiction
  | @next h x y p ps head tail ih =>
    let start := s.bits.length
    let mid := put s ps.isEmpty p
    obtain ⟨fits,eq⟩ := put_eq initial ps.isEmpty head
    obtain ⟨wire,size⟩ := good head start ps.isEmpty
    have len : mid.bits.length = advance p start := by
      rw [size];unfold mid start;rw [eq,List.length_append]
    by_cases empty : ps = []
    · subst ps;cases tail
      rw [write,write,List.append_nil]
      exact ⟨fits,len,_,eq,.last wire⟩
    · obtain ⟨safe,price,b,emit,spec⟩ := ih empty fits
      have flag : ps.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
      have used := congrArg List.length eq
      rw [List.length_append] at used
      rw [used] at spec
      rw [write]
      refine ⟨safe,?_,bits start ps.isEmpty p ++ b,?_,?_⟩
      · rw [price,len];rfl
      · rw [emit,eq,List.append_assoc]
      · have w : Block .complete 32768 start h false x (bits start ps.isEmpty p) := by
          rw [flag] at wire ⊢;exact wire
        exact .cons w spec

theorem serialized (ok : Chain h ps xs) (live : ps ≠ []) :
    Stream .complete 32768 h xs (serialize ps) ∧
    (serialize ps).length = (position 0 ps + 7)/8 := by
  obtain ⟨safe,price,bs,eq,wire⟩ :=
    written ok live (s := {}) ⟨Writer.initial,by change 0 ≤ 64;decide⟩
  change (write {} ps).bits = bs at eq
  rw [serialize,Writer.finish_eq safe.1]
  exact ⟨eq.symm ▸ wire.pack,by rw [pack_length,price];rfl⟩

structure Sound (g : Cut.Graph Piece) (h : Bytes) (pre : Nat → Bytes) : Prop where
  base : pre 0 = []
  cost : g.advance = advance
  step : ∀ j e, e ∈ g.incoming (j+1) → ∃ xs,
    pre e.src ++ xs = pre (j+1) ∧ Valid (h++pre e.src) xs e.piece

variable {g : Cut.Graph Piece} {pre : Nat → Bytes} {i : Nat} {x : Cut.Label Piece}

theorem assembled (ok : Sound g h pre) (path : Cut.Path g i x) :
    Chain h x.rev.reverse (pre i) ∧ position 0 x.rev.reverse = x.cost := by
  induction path with
  | origin => rw [ok.base];exact ⟨.empty,rfl⟩
  | @edge j e y mem _ ih =>
    obtain ⟨out,eq,valid⟩ := ok.step j e mem
    simp only [Cut.append,List.reverse_cons,← eq,ok.cost]
    exact ⟨ih.1.snoc valid,by rw [← ih.2,position,List.foldl_append];rfl⟩

def wire (x : Cut.Label Piece) := serialize x.rev.reverse

theorem path_wire (ok : Sound g h pre) (path : Cut.Path g i x) (pos : 0 < i) :
    Stream .complete 32768 h (pre i) (wire x) ∧
    (wire x).length = (x.cost+7)/8 := by
  have live : x.rev.reverse ≠ [] := by
    cases path with
    | origin => omega
    | edge => simp [Cut.append]
  obtain ⟨chain,eq⟩ := assembled ok path
  rw [wire,← eq]
  exact serialized chain live

theorem optimal (ok : Sound g h pre) (pos : 0 < i) (path : Cut.Path g i x) :
    (wire (Cut.solve g i)).length ≤ (wire x).length := by
  have best := Cut.solved g i
  rw [(path_wire ok best.path pos).2,(path_wire ok path pos).2]
  exact Nat.div_le_div_right (Nat.add_le_add_right (best.least x path) 7)

end RCompress.Deflate.Split
