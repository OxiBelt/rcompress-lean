import RCompress.Formats.Brotli.Data.Luts
import RCompress.Formats.Brotli.Dictionary
import RCompress.Formats.Brotli.Hex
import RCompress.Formats.Gzip.Fields
import RCompress.Algorithms.CRCLanes

/-! Normative data from RFC 7932 §7 and appendices A and B. See
    Data/LICENSE for attribution, and ExtractRFC.lean for regeneration. -/
namespace RCompress.Brotli

def depths : List Nat :=
  [0,0,0,0,10,10,11,11,10,10,10,10,10,9,9,8,7,7,8,7,7,6,6,5,5]

theorem dictionarySize : offset depths depths.length = 122784 := by decide +kernel

structure ContextTables where
  low : Array UInt8
  high : Array UInt8
  signed : Array UInt8
  sizes : low.size = 256 ∧ high.size = 256 ∧ signed.size = 256
  bounds : (low.all (· < 64)) = true ∧ (high.all (· < 4)) = true ∧
    (signed.all (· < 8)) = true

def contextTables : ContextTables where
  low := Data.Lut0
  high := Data.Lut1
  signed := Data.Lut2
  sizes := by decide +kernel
  bounds := by decide +kernel

structure Standard where
  data : Array UInt8
  transforms : Array Transform
  context : ContextTables
  size : data.size = 122784
  count : transforms.size = 121
  short : transforms.toList.all (fun t => t.lead.length + t.trail.length ≤ 13) = true

def Standard.dict (s : Standard) : Dictionary := ⟨⟨depths,s.data⟩,s.transforms⟩

theorem Standard.valid (s : Standard) : s.dict.words.Valid := dictionarySize.trans s.size.symm

theorem Standard.max_word (s : Standard) {n id : Nat} {out : Bytes}
    (legal : n ≤ 24) (ok : s.dict.get n id = some out) : out.length ≤ 37 := by
  have limit : ∀ t ∈ s.dict.transforms, t.lead.length + t.trail.length ≤ 13 := by
    intro t mem
    have inside : t ∈ s.transforms.toList := by simpa [Standard.dict] using mem
    exact of_decide_eq_true (List.all_eq_true.mp s.short _ inside)
  exact Nat.le_trans (Dictionary.result_bound s.valid ok limit) (by omega)

def parseTransforms : Nat → Bytes → Option (List Transform)
  | 0, xs => if xs = [] then some [] else none
  | n+1, xs => do
    let (lead,b :: r) ← Gzip.terminated xs | none
    let op ← appendixAction b.toNat
    let (trail,r) ← Gzip.terminated r
    let tail ← parseTransforms n r
    return ⟨lead,op,trail⟩ :: tail

def loadData (text : String) (size crc : Nat) : Option (Array UInt8) := do
  let xs ← unhex text
  if xs.size = size ∧ CRC.digest4 xs.toList = crc then some xs else none

/-- Loading is checked executable evidence. Theorems above quantify over
    any input satisfying the independently checked shape constraints. -/
def standard : Option Standard := do
  let data ← loadData (include_str "Data" / "dictionary.hex") 122784 0x5136cb04
  let table ← loadData (include_str "Data" / "transforms.hex") 648 0x3d965f81
  if CRC.digest4 Data.Lut0.toList ≠ 0x8e91efb7 ∨ CRC.digest4 Data.Lut1.toList ≠ 0xd01a32f4 ∨
      CRC.digest4 Data.Lut2.toList ≠ 0x0dd7a0d6 then return ← none
  let ts := (← parseTransforms 121 table.toList).toArray
  if ok : data.size = 122784 ∧ ts.size = 121 ∧
      ts.toList.all (fun t => t.lead.length + t.trail.length ≤ 13) = true then
    return ⟨data,ts,contextTables,ok.1,ok.2.1,ok.2.2⟩
  else none

def contextID (tables : ContextTables) (mode : Nat) (x y : UInt8) : Nat :=
  match mode with
  | 0 => x.toNat % 64
  | 1 => x.toNat / 4
  | 2 => (tables.low[x.toNat]?.getD 0).toNat ||| (tables.high[y.toNat]?.getD 0).toNat
  | _ => (tables.signed[x.toNat]?.getD 0).toNat * 8 ||| (tables.signed[y.toNat]?.getD 0).toNat

theorem context_bound (tables : ContextTables) (mode : Nat) (x y : UInt8) :
    contextID tables mode x y < 64 := by
  have entry {a : Array UInt8} {k : UInt8} (size : a.size = 256) (bound : a.all (· < k) = true)
      (b : UInt8) : (a[b.toNat]?.getD 0).toNat < k.toNat := by
    have fit : b.toNat < a.size := by rw [size]; exact b.toNat_lt
    rw [Array.getElem?_eq_getElem fit,Option.getD_some]
    exact of_decide_eq_true (Array.all_eq_true.mp bound _ fit)
  have u : (tables.low[x.toNat]?.getD 0).toNat < 64 := entry tables.sizes.1 tables.bounds.1 x
  have v : (tables.high[y.toNat]?.getD 0).toNat < 4 := entry tables.sizes.2.1 tables.bounds.2.1 y
  have s (i) : (tables.signed[UInt8.toNat i]?.getD 0).toNat < 8 :=
    entry tables.sizes.2.2 tables.bounds.2.2 i
  have p : x.toNat < 256 := x.toNat_lt
  unfold contextID
  split
  · omega
  · omega
  · exact Nat.or_lt_two_pow (n := 6) u (by omega)
  · have := s x
    have := s y
    exact Nat.or_lt_two_pow (n := 6) (by omega) (by omega)

end RCompress.Brotli
