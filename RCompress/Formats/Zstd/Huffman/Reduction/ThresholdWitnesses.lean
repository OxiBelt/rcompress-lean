import RCompress.Formats.Zstd.Huffman.Reduction.EarliestOrigin

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def binaryTable (k : Nat) : Description := ⟨5,[↑k,↑(32-k : Nat)]⟩


abbrev Band := Fin 10

def stop (j : Band) : Pairs.Origin :=
  ([1,4,9,18,31,49,78,121,187,240] : List Pairs.Origin)[j.val]'(by simp)

def coefficient (j : Band) :=
  [5,5,10,17,21,25,27,29,30,30][j.val]'(by simp)

def expected (j : Band) := j.val+5

def group (a : Pairs.Origin) : Band :=
  let n := a.val
  if n ≤ 1 then 0 else if n ≤ 4 then 1 else if n ≤ 9 then 2
  else if n ≤ 18 then 3 else if n ≤ 31 then 4 else if n ≤ 49 then 5
  else if n ≤ 78 then 6 else if n ≤ 121 then 7 else if n ≤ 187 then 8 else 9

def selected (j : Band) := binaryTable (coefficient j)

theorem domain : ∀ a : Pairs.Origin, a.val ≤ (stop (group a)).val := by decide +kernel

theorem runs : ∀ j : Band, group (stop j) = j ∧ 5 ≤ expected j ∧
    expected j ≤ 14 ∧ coefficient j ∈ [5,10,17,21,25,27,29,30] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem witnesses : ∀ j : Band,
    quote (selected j) (Pairs.weights (stop j)) = some (expected j) := by decide +kernel

end RCompress.Zstd.Huffman.Reduction
