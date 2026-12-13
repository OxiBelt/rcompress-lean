import RCompress.Formats.Deflate.DynamicPass

namespace RCompress.Deflate.Reprice.Trap
open LZ RCompress.Deflate.Dynamic

def books : Books := ⟨dense.literals,[2,1,2],dense.left,by decide +kernel⟩
def graph := Shortest.graph [0,0] [0,0,0] 1 2

theorem valid : CountsOK books ∧ Legal .complete books.literals books.distances := by unfold CountsOK; decide +kernel

theorem inversion :
    ((graph.spans 2).flatMap Span.tokens = [.copy 1 3]) ∧
    ((graph.ranked (separate books 145).distanceCost 2).flatMap Span.tokens = [.copy 2 3]) ∧
    fees books 145 (.copy 2 3) + 1 = fees books 145 (.copy 1 3) ∧
    fees books 145 (.copy 1 3) < 3*fees books 145 (.lit 0) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  have eq : graph.candidates 2 = [⟨1,3,3⟩,⟨2,3,3⟩] := by decide +kernel
  rw [Graph.ranked,eq,Graph.reorder,List.mergeSort_pair]
  decide +kernel
end RCompress.Deflate.Reprice.Trap
