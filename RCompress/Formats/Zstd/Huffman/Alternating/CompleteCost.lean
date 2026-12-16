import RCompress.Formats.Zstd.Huffman.Alternating.DescriptionMinimum
import RCompress.Formats.Zstd.Huffman.Pairs.LiteralStream

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

variable {d : Description} {ws : List Nat} {raw : Bytes}

theorem minimum (chosen : compressedWeights d ws = some raw) (other : Bytes)
    (alt : Form d ws other) : raw.length ≤ other.length := by
  obtain ⟨out,h,_,le⟩ := repair alt
  rw [chosen] at h
  cases h
  exact le

theorem none_iff (valid : d.Valid 6 12) (short : ws.length ≤ 255) :
    compressedWeights d ws = none ↔ ¬ ∃ raw, Form d ws raw := by
  constructor
  · rintro miss ⟨raw,alt⟩
    obtain ⟨_,h,_⟩ := repair alt
    rw [miss] at h
    contradiction
  · intro empty
    cases eq : compressedWeights d ws with
    | none => rfl
    | some blob => exact (empty ⟨blob,emitted valid short eq⟩).elim

theorem smallest (valid : d.Valid 6 12) (short : ws.length ≤ 255)
    (hit : compressedWeights d ws = some raw) :
    Form d ws raw ∧ ∀ other, Form d ws other → raw.length ≤ other.length :=
  ⟨emitted valid short hit,minimum hit⟩

namespace Example

def table : Description := ⟨5,[25,7]⟩
def shorter : Bytes := [80,250,67,233,139]
def longer : Bytes := [67,233,15,165,47,2]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem gap :
    writeDuo (build table.log table.weights) (Pairs.weights 1) = some shorter ∧
    DuoPayload (build table.log table.weights) (Pairs.weights 1) longer ∧
    longer.length = shorter.length+1 := by
  rw [← duo_iff]
  decide +kernel

def field (body : Bytes) :=
  let payload := table.bytes ++ body
  little 1 payload.length ++ payload

theorem legal : table.Valid 6 12 := by
  simp [table,Description.Valid,multiple,FSE.Fits]

theorem both :
    Form table (Pairs.weights 1) (field shorter) ∧
    Form table (Pairs.weights 1) (field longer) ∧
    (field longer).length = (field shorter).length+1 := by
  have cap : table.bytes.length = 2 := by rw [Description.bytes,pack_length];decide +kernel
  have a : shorter.length = 5 := rfl
  have b : longer.length = 6 := rfl
  refine ⟨⟨_,_,legal.emits,writeDuo_spec (build_size ..) (by decide) gap.1,
      by rw [List.length_append,cap,a];decide,rfl⟩,
    ⟨_,_,legal.emits,gap.2.1,by rw [List.length_append,cap,b];decide,rfl⟩,?_⟩
  simp only [field,List.length_append,little_length,a,b]
  omega

end Example

end RCompress.Zstd.Huffman.Alternating
