import RCompress.Formats.Zstd.Huffman.Reduction.BinaryMenu

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

variable {ws : List Nat} {raw : Bytes}

theorem pairForm (binary : Binary ws) (one : 1 ∈ ws) {desc : Description}
    (h : Form desc ws raw) : ∃ other, Rival reduced ws other ∧ other.length ≤ raw.length := by
  obtain ⟨d,ps⟩ := desc
  have ok := eligible h
  have live := ok.2.2.2 1 one
  rcases ps with _|⟨x,(_|⟨y,tail⟩)⟩
  · contradiction
  · contradiction
  have pos : y ≠ 0 := by
    change 0 < y.natAbs at live
    omega
  have fits := Exchange.residual ok.1.2.2.2.2.2
  obtain ⟨fit,same,cap,price⟩ := optimum (putCounts_spec fits)
  obtain ⟨other,valid,le⟩ := rewriteCost binary h pos fit cap same.symm price
  exact ⟨other,⟨_,member ok.1 pos,valid⟩,le⟩

theorem covers (binary : Binary ws) (one : 1 ∈ ws) (wire : WeightSpec ws raw) :
    ∃ other, Rival reduced ws other ∧ other.length ≤ raw.length := by
  rcases allMethods wire with direct|⟨d,form⟩
  · exact ⟨raw,⟨.plain,List.mem_cons_self,direct⟩,Nat.le_refl _⟩
  · exact pairForm binary one form

def search (ws : List Nat) := emit reduced ws

theorem noLoss (binary : Binary ws) (one : 1 ∈ ws) (wire : WeightSpec ws raw) :
    ∃ best, search ws = some best ∧ WeightSpec ws best ∧ best.length ≤ raw.length := by
  obtain ⟨_,h,le⟩ := covers binary one wire
  obtain ⟨out,hit,min⟩ := possible h
  exact ⟨_,hit,(successful hit).2.1,Nat.le_trans min le⟩

theorem exactWeight (binary : Binary ws) (one : 1 ∈ ws) (h : search ws = some raw) :
    WeightSpec ws raw ∧ ∀ other, WeightSpec ws other → raw.length ≤ other.length := by
  refine ⟨(successful h).2.1,?_⟩
  intro other rival
  obtain ⟨_,same,_,le⟩ := noLoss binary one rival
  rw [h] at same
  cases same
  exact le

theorem exactBook (a : Pairs.Origin) :
    ∃ h, search (Pairs.weights a) = some h ∧ BookSpec (Pairs.book a) h ∧
    h.length ≤ (Alternating.small a).length ∧
      ∀ other, BookSpec (Pairs.book a) other → h.length ≤ other.length := by
  have yes : Binary (Pairs.weights a) := by
    simp only [Binary,Pairs.weights,List.mem_append,List.mem_replicate];omega
  have live : 1 ∈ Pairs.weights a := by simp [Pairs.weights]
  have complete : Complete (Pairs.weights a) (Pairs.book a).widths (Pairs.book a).depth :=
    Pairs.complete a
  obtain ⟨initial,proof,done⟩ := (witness a).1
  have eq := (recover done).symm.trans (recover complete)
  subst initial
  obtain ⟨h,hit,shape,le⟩ := noLoss yes live proof
  refine ⟨h,hit,Pairs.transmitted shape,le,?_⟩
  rintro other ⟨given,spelling,kind⟩
  have same := (recover kind).symm.trans (recover complete)
  subst given
  exact (exactWeight yes live hit).2 _ spelling

end RCompress.Zstd.Huffman.Reduction
