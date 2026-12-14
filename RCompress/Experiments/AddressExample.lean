import RCompress.Formats.Brotli.WindowFloor

namespace RCompress.Brotli.Resize.Example
open LZ

/-- One byte beyond the smallest window. Shift a two-byte match
    between local output and the final byte of a shared prefix. -/
def prior : Buffer := Array.replicate 1009 0

def head (b : UInt8) := fromDictionary #[b] prior 1009 1 2

theorem changed_address :
    address 1 1008 ⟨1009,1009⟩ = .shared 1 ∧
    address 1 2032 ⟨1009,1009⟩ = .history 1009 := by decide +kernel

theorem tail (b : UInt8) : head b = appendCopy (prior.push b) 1009 1 := by
  unfold head fromDictionary
  have one : (#[b] : Array UInt8).extract 0 1 = #[b] := by
    rw [show 1 = (#[b] : Array UInt8).size by rfl,Array.extract_size]
  simp [one,Array.append_singleton]

theorem collision : head 0 = appendCopy prior 1009 2 := by
  rw [tail]
  conv => rhs; rw [appendCopy]
  simp [prior]

theorem separated : (head 1)[1009]? = some 1 ∧
    (appendCopy prior 1009 2)[1009]? = some 0 := by
  rw [← collision,tail,tail]
  simp only [appendCopy,Array.getElem?_push,prior,Array.size_push,Array.size_replicate]
  decide +kernel

/-- The same address split can change a transformed word ID,
    without a switch to local output. -/
theorem moved_word :
    address 0 1008 ⟨3000,2036⟩ = .word 1027 ∧
    address 0 2032 ⟨3000,2036⟩ = .word 3 := by decide +kernel

end RCompress.Brotli.Resize.Example
