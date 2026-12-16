import RCompress.Formats.Zstd.Huffman.Reduction.SpreadProjection

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

structure Exchange (log : Nat) (x y : Int) (ps qs : Distribution) : Prop where
  allowed : 4 ≤ log
  before : Fits (2^log) (x::y::ps)
  after : Fits (2^log) (x::y::qs)
  same : count ps = count qs

namespace Exchange

variable {log s : Nat} {x y : Int} {ps qs : Distribution}

theorem flip (h : Exchange log x y ps qs) : Exchange log x y qs ps :=
  ⟨h.allowed,h.after,h.before,h.same.symm⟩

theorem residual {m : Nat} {p : Distribution} (h : Fits m (x::y::p)) :
    Fits (room m x y) p := by
  rw [Fits,Fits] at h
  exact h.2.2.2.2.2.2

theorem source (h : Exchange log x y ps qs) (small : s < 2) :
    (build log (x::y::ps)).source s = (build log (x::y::qs)).source s := by
  rw [built_source h.allowed h.before,built_source h.allowed h.after,
    ← keep small,projectedTable log x y (residual h.before) (residual h.after) h.same,
    keep small]

theorem sameIndex (h : Exchange log x y ps qs) (small : s < 2) :
    (build log (x::y::ps)).index s = (build log (x::y::qs)).index s := by
  simp only [Table.index,Table.split,h.source small]
  rfl

end Exchange

end RCompress.Zstd.Huffman.Reduction
