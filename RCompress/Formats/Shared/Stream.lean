import RCompress.Formats.Shared.Compile
import RCompress.Formats.Brotli.Aligned

namespace RCompress.Shared
open Brotli Wire

def inflate (s : Standard) (d : File) (limit : Nat) :=
  decode s.context (d.compile s) true limit

def decompress (s : Standard) (largeDictionary : Bool) (dictionary : Bytes)
    (limit : Nat) (xs : Bytes) : Option Bytes := do
  let d ← File.read largeDictionary dictionary
  inflate s d limit xs

def Represents (s : Standard) (largeDictionary : Bool) (dictionary input output : Bytes) :=
  ∃ d, File.WireWord largeDictionary d dictionary ∧
    Stream s.context (d.compile s) true input output

variable {s : Standard} {d : File} {large : Bool} {dict xs out : Bytes} {limit : Nat}

theorem decompress_iff : decompress s large dict limit xs = some out ↔
    out.length ≤ limit ∧ Represents s large dict xs out := by
  simp only [decompress,Option.bind_eq_bind,Option.bind_eq_some_iff,File.read_iff,inflate,decode_iff,Represents]
  grind

theorem via_file (s : Standard) (ok : d.Valid large) (k : Nat) (xs : Bytes) :
    decompress s large d.put k xs = inflate s d k xs := by
  simp [decompress,File.roundtrip ok]

theorem stored_roundtrip (s : Standard) (ok : d.Valid large) (fit : xs.length ≤ limit) :
    decompress s large d.put limit (directStore xs) = some xs := by
  rw [via_file _ ok,directStore_eq]
  exact decode_iff.mpr ⟨fit,store_spec ..⟩

/-- Legal long or ordinary windows with the correct absolute bit
    position for the first byte-aligned literal payload. -/
def windowStore (w : Window) (xs : Bytes) := pack (w.wire ++ rawBlocks w.wire.length xs)

theorem window_roundtrip (s : Standard) (d : File) {w : Window}
    (valid : w.Valid true) (fit : xs.length ≤ limit) :
    inflate s d limit (windowStore w xs) = some xs := by
  have read := window_read valid []
  rw [List.append_nil] at read
  exact decode_iff.mpr ⟨fit,_,_,_,_,accept_of_run read,raw_blocks_valid _ _ {} xs,
    by simp [History.put],unpack_pack _⟩

end RCompress.Shared
