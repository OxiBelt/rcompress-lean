import RCompress.Formats.Brotli.Segmentation.TransferAddresses

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

/-- Each incoming counter q fixes the first q+1 mask bits. Only
    three, two and one trailing bits survive, per operation. -/
def compress (s : Nat) :=
  digit 16 s 0/2 + 8*(digit 16 s 1/4) + 32*(digit 16 s 2/8)

def shrink (m : Nat) := compress (m%4096)+64*compress (m/4096)

def widen (c : Nat) :=
  1+2*(c%8)+16*(2+4*(c/8%4))+256*(4+8*(c/32%2))

def decode (k : Nat) := widen (k%64)+4096*(widen (k/64)+8*4096)

theorem room (s : Nat) : compress s < 64 := by
  have a := indexBound (by decide : 0 < 16) s 0
  have b := indexBound (by decide : 0 < 16) s 1
  have c := indexBound (by decide : 0 < 16) s 2
  unfold compress
  omega

theorem fit (m : Nat) : shrink m < 4096 := by
  have a := room (m%4096)
  have b := room (m/4096)
  unfold shrink;omega

set_option maxRecDepth 6000 in
theorem restored : ∀ k : Fin 60, decode (shrink (pattern k.val)) = pattern k.val := by
  decide +kernel

def patterns : Array UInt16 :=
  ((List.range 60).map (fun k => UInt16.ofNat (shrink (pattern k)))).toArray

theorem records : patterns.size = 60 := by simp [patterns]

def fetch (key : Nat) := patterns[key]?.map fun m => decode m.toNat

theorem fetch_eq {key : Nat} (valid : key < 60) : fetch key = some (pattern key) := by
  have le := fit (pattern key)
  simp only [fetch,patterns,List.getElem?_toArray,List.getElem?_map,List.getElem?_range valid,
    Option.map_some,UInt16.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega : shrink (pattern key) < 2^16)]
  exact congrArg some (restored ⟨_,valid⟩)

theorem readMarks {xs : Bytes} (len : xs.length = 4) :
    fetch (address (code xs)) = some (masks xs) := by
  rw [fetch_eq (low _),recover len]

end Tile

end RCompress.Brotli.Segment
