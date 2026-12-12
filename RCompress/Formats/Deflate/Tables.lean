import RCompress.Formats.Bands
import RCompress.Algorithms.Pruning

/-! RFC 1951 §§3.2.5–3.2.6. Endpoints are inclusive. A length of 258
    uses symbol 285. Offset 31 of symbol 284 is outside its listed range. -/
namespace RCompress.Deflate
open Wire LZ

def limits : Limits := ⟨32768, 3, 258⟩

def lengths : List Band := [
  ⟨3,3,0⟩, ⟨4,4,0⟩, ⟨5,5,0⟩, ⟨6,6,0⟩, ⟨7,7,0⟩, ⟨8,8,0⟩, ⟨9,9,0⟩, ⟨10,10,0⟩,
  ⟨11,12,1⟩, ⟨13,14,1⟩, ⟨15,16,1⟩, ⟨17,18,1⟩,
  ⟨19,22,2⟩, ⟨23,26,2⟩, ⟨27,30,2⟩, ⟨31,34,2⟩,
  ⟨35,42,3⟩, ⟨43,50,3⟩, ⟨51,58,3⟩, ⟨59,66,3⟩,
  ⟨67,82,4⟩, ⟨83,98,4⟩, ⟨99,114,4⟩, ⟨115,130,4⟩,
  ⟨131,162,5⟩, ⟨163,194,5⟩, ⟨195,226,5⟩, ⟨227,257,5⟩, ⟨258,258,0⟩]

def offsets : List Band := [
  ⟨1,1,0⟩, ⟨2,2,0⟩, ⟨3,3,0⟩, ⟨4,4,0⟩, ⟨5,6,1⟩, ⟨7,8,1⟩,
  ⟨9,12,2⟩, ⟨13,16,2⟩, ⟨17,24,3⟩, ⟨25,32,3⟩, ⟨33,48,4⟩, ⟨49,64,4⟩,
  ⟨65,96,5⟩, ⟨97,128,5⟩, ⟨129,192,6⟩, ⟨193,256,6⟩, ⟨257,384,7⟩, ⟨385,512,7⟩,
  ⟨513,768,8⟩, ⟨769,1024,8⟩, ⟨1025,1536,9⟩, ⟨1537,2048,9⟩,
  ⟨2049,3072,10⟩, ⟨3073,4096,10⟩, ⟨4097,6144,11⟩, ⟨6145,8192,11⟩,
  ⟨8193,12288,12⟩, ⟨12289,16384,12⟩, ⟨16385,24576,13⟩, ⟨24577,32768,13⟩]

theorem lengths_valid : Band.check 3 259 lengths = true := by decide +kernel
theorem distances_valid : Band.check 1 32769 offsets = true := by decide +kernel
theorem offsets_ordered : offsets.Pairwise (fun a b => a.width ≤ b.width) := by decide +kernel

def symbolWidth (x : Nat) : Nat :=
  if x < 144 then 8 else if x < 256 then 9 else if x < 280 then 7 else 8

def symbolCode (x : Nat) : Nat :=
  if x < 144 then x + 48 else if x < 256 then x + 256 else if x < 280 then x - 256 else x - 88

def fixedWord (x : Nat) := high (symbolWidth x) (symbolCode x)

def lengthSymbol (n : Nat) := 257 + Band.find n lengths

theorem symbol_fits {x : Nat} (hx : x < 288) : symbolCode x < 2^symbolWidth x := by
  unfold symbolCode symbolWidth
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem length_range {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 258) :
    257 ≤ lengthSymbol n ∧ lengthSymbol n ≤ 285 := by
  have e : Band.find n lengths < 29 := Band.find_lt lengths_valid lo (by omega)
  unfold lengthSymbol
  omega

theorem distance_range {d : Nat} (lo : 0 < d) (hi : d ≤ 32768) :
    Band.find d offsets < 30 :=
  Band.find_lt distances_valid lo (by omega)

def fixedPrice : Token → Nat
  | .lit x => symbolWidth x.toNat
  | .copy d n =>
      symbolWidth (lengthSymbol n) + (Band.selected lengths n).width +
      5 + (Band.selected offsets d).width

theorem fixed_ordered : OrderedPrice limits fixedPrice := by
  intro d e n pos le r
  have upper : e ≤ 32768 := r.1
  simp only [fixedPrice]
  exact Nat.add_le_add_left
    (Band.selected_mono offsets_ordered distances_valid pos le (by omega)) _

theorem fixed_frontier (w : Nat) (h s : Bytes) (c : Cost) :
    c ∈ frontier (candidates (reduced limits w) h s (directCharge fixedPrice w)) ↔
    Cost.Efficient (Attainable limits h s (bill (directCharge fixedPrice w))) c :=
  reduced_exact fixed_ordered w h s c

end RCompress.Deflate
