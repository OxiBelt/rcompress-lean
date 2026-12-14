import RCompress.Formats.Deflate.AlignJoin

namespace RCompress.Deflate.Splice.Align
open Wire

/-- A different shift objective makes the three choices incomplete.
    The left stream is one empty fixed block. The right emits one
    low literal, costing eighteen bits. -/
def biased (p : Nat) := if p%8 = 0 then 0 else if p%8 = 4 then 1 else 2

def low : Piece := .fixed (body fixedLL fixedD [.lit 42])

def score (pad : List Piece) : Bill :=
  let p := endAt 10 pad
  ⟨ceiling (endAt p [low]),biased p,pad.length⟩

theorem changes :
    score [ten] = ⟨5,1,1⟩ ∧ score [] = ⟨4,2,0⟩ ∧
    score (pieces 10 .fixed) = ⟨8,0,3⟩ ∧ score [raw] = ⟨9,0,1⟩ := by decide +kernel

theorem trap : ∀ a ∈ menu 10, ¬ (score (pieces 10 a)).noWorse (score [ten]) := by
  intro a _
  obtain ⟨mid,left,right,last⟩ := changes
  rw [mid]
  cases a with
  | direct =>
    change ¬ (score []).noWorse _
    rw [left];simp [Bill.noWorse]
  | fixed => rw [right];simp [Bill.noWorse]
  | stored =>
    change ¬ (score [raw]).noWorse _
    rw [last];simp [Bill.noWorse]

theorem possible (pad : List Piece) (valid : Parts .complete pad []) :
    Stream .complete 32768 [] [42] (output ([ten]++pad++[low])) := by
  have head : Emits .complete 32768 [] [] [ten] := filler (repeats _ 1) _
  have endAt : LZ.Expands limits [] [.lit 42] [42] := LZ.literals _ _ [42]
  have last : Emits .complete 32768 [] [42] [low] :=
    ⟨_,.cons (.fixed (body_encoding.mpr ⟨fixed_ready endAt,rfl⟩)) .nil,endAt⟩
  rw [written]
  exact ((head.combine (filler valid _)).combine last).stream (by simp)

end RCompress.Deflate.Splice.Align
