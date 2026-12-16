import RCompress.Formats.Zstd.Huffman.Reduction.EightTables

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def project : Method → Method
  | .normalized ⟨d,x::y::ps⟩ =>
    .normalized ⟨d,x::y::choose (room (2^d) x y) (count ps)⟩
  | other => other

theorem uniform {p : Method} {a : Pairs.Origin} {data : Bytes}
    (h : p.Rel (Pairs.weights a) data) :
    project p ∈ reduced ∧ ∃ other, (project p).Rel (Pairs.weights a) other ∧
      other.length ≤ data.length := by
  rcases p with _|⟨d,ps⟩
  · exact ⟨List.mem_cons_self,data,h,Nat.le_refl _⟩
  obtain ⟨binary,one,_⟩ := input a
  change Form _ _ _ at h
  have valid := eligible h
  have live := valid.2.2.2 1 one
  rcases ps with _|⟨x,(_|⟨y,tail⟩)⟩
  · contradiction
  · contradiction
  have pos : y ≠ 0 := by change 0 < y.natAbs at live;omega
  have fits := Exchange.residual valid.1.2.2.2.2.2
  obtain ⟨fit,same,cap,low⟩ := optimum (putCounts_spec fits)
  obtain ⟨v,ok,le⟩ := rewriteCost binary h pos fit cap same.symm low
  exact ⟨member valid.1 pos,v,ok,le⟩

def Reaches (p : Method) (j : Band) :=
  ∃ bytes, p.Rel (Pairs.weights (stop j)) bytes ∧ bytes.length ≤ expected j

theorem project_reaches {p : Method} {j : Band} (h : Reaches p j) :
    project p ∈ reduced ∧ Reaches (project p) j := by
  obtain ⟨_,hit,cost⟩ := h
  obtain ⟨member,v,ok,le⟩ := uniform hit
  exact ⟨member,v,ok,Nat.le_trans le cost⟩

end RCompress.Zstd.Huffman.Reduction
