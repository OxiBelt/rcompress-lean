import RCompress.Formats.Deflate.Learned.DistanceMaximum

namespace RCompress.Deflate.Learned.Extreme
open LZ RCompress.Deflate.Dynamic

def widths : List Nat := [1,2,3,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,0,15,0,15]

def book : Books where
  literals := dense.literals
  distances := widths
  left := dense.left
  right := by decide +kernel

theorem complete : Legal .complete book.literals book.distances :=
  ⟨dense_legal.1,dense_legal.2.1,.inr (.inl (by decide +kernel))⟩

theorem counts : CountsOK book :=
  ⟨dense_counts.1,dense_counts.2.1,by decide,by decide⟩

theorem header : HeaderSpec .complete book (Training.header book) := by
  obtain ⟨bits,eq,legal⟩ := write_exists counts complete
  rwa [Training.header,eq,Option.getD_some]

def prices := [1,2,3] ++ List.range' 5 24

set_option maxRecDepth 4096 in
theorem exact : rates book = prices ∧ alphabet book = prices ∧
    hole book = 4 ∧ prices.map (index (hole book)) = List.range 27 := by
  decide +kernel

theorem peak : (alphabet book).length = 27 := by rw [exact.2.1];rfl

theorem optimum : (∀ b : Books, (alphabet b).length ≤ 27) ∧
    ∃ b : Books, CountsOK b ∧ Legal .complete b.literals b.distances ∧
      (alphabet b).length = 27 := ⟨maximum,book,counts,complete,peak⟩

end RCompress.Deflate.Learned.Extreme
