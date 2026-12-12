import RCompress.Formats.Deflate.DynamicEncode

namespace RCompress.Experiments.Headers
open Deflate Dynamic Wire PrefixCode

/-- Two one-bit literal symbols (255 and end) and two distance symbols.
    All four nonzero lengths form a single run across the split. -/
def crossing : Books :=
  ⟨List.replicate 255 0 ++ [1,1], [1,1], by decide +kernel,by decide⟩

theorem crossing_counts : CountsOK crossing := by unfold CountsOK; decide +kernel
theorem crossing_legal : Legal .complete crossing.literals crossing.distances := by decide +kernel

def crossHeader := (write .complete crossing menu).getD []

theorem cross_valid : HeaderSpec .complete crossing crossHeader := by
  obtain ⟨_,e,ok⟩ := write_exists crossing_counts crossing_legal
  rwa [crossHeader,e,Option.getD_some]

def emptyBlock := pack (low 3 5 ++ crossHeader ++ body crossing.ll crossing.dd [])

def rle := fastBook .shorterFirst (scatter runFields) (depth := 7) (by decide +kernel)

/-- A longest allowed zero run can leave a costly singleton. -/
def longest139 := (Run.mk 18 127).bits rle ++ (Run.mk 0 0).bits rle
def split139 := (Run.mk 18 125).bits rle ++ (Run.mk 16 0).bits rle

theorem zero_split :
    Widths rle none (List.replicate 139 0) longest139 ∧
    Widths rle none (List.replicate 139 0) split139 ∧
    longest139.length = 15 ∧ split139.length = 13 := by
  have read (bs : Bits) (e : readWidths rle none 139 bs = some (List.replicate 139 0,[])) :
      Widths rle none (List.replicate 139 0) bs := by
    obtain ⟨_,_,spec,eq⟩ := widths_iff.mp e
    rwa [eq,List.append_nil]
  exact ⟨read _ (by decide +kernel),read _ (by decide +kernel),by decide +kernel,by decide +kernel⟩

end RCompress.Experiments.Headers
