import RCompress.Formats.Zstd.Huffman.Reduction.QuoteInvariance

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem usesMass {n : Nat} {ps : Distribution} (fit : Fits n ps) :
    0 < (ps.filter (· != 0)).length ↔ 0 < n := by
  induction ps generalizing n with
  | nil =>
    have e : n = 0 := fit
    simp [e]
  | cons x ps ih =>
    rw [Fits] at fit
    by_cases e : x = 0
    · subst x
      simpa using ih fit.2.2.2
    · simp [e,fit.1]

variable {d : Nat} {x y : Int} {ps qs : Distribution} {ws : List Nat} {raw : Bytes}

theorem portable (h : (Description.mk d (x::y::ps)).Valid 6 12)
    (live : y ≠ 0) (fit : Fits (room (2^d) x y) qs) (len : qs.length ≤ ps.length) :
    (Description.mk d (x::y::qs)).Valid 6 12 := by
  obtain ⟨lo,hi,cap,depth,mass,total⟩ := h
  have original := Exchange.residual total
  rw [Fits,Fits] at total
  refine ⟨lo,hi,cap,?_,?_,?_⟩
  · simp only [List.length_cons] at depth ⊢
    omega
  · by_cases missing : x = 0
    · have sum : 0 < (ps.filter (· != 0)).length := by
        simp [multiple,missing,live] at mass
        omega
      have := (usesMass fit).mpr ((usesMass original).mp sum)
      simp [multiple,missing,live]
      omega
    · simp [multiple,missing,live]
  · simp only [Fits,room] at fit ⊢
    exact ⟨total.1,total.2.1,total.2.2.1,total.2.2.2.1,total.2.2.2.2.1,
      total.2.2.2.2.2.1,fit⟩

theorem rewriteCost (binary : Binary ws)
    (h : Form ⟨d,x::y::ps⟩ ws raw) (live : y ≠ 0)
    (fit : Fits (room (2^d) x y) qs) (len : qs.length ≤ ps.length) (same : count ps = count qs)
    (bill : (putCounts (room (2^d) x y) qs).length ≤
      (putCounts (room (2^d) x y) ps).length) :
    ∃ other, Form ⟨d,x::y::qs⟩ ws other ∧ other.length ≤ raw.length := by
  have ok := (eligible h).1
  have fresh := portable ok live fit len
  have lo : 5 ≤ d := ok.1
  have move : Exchange d x y ps qs := ⟨by omega,ok.2.2.2.2.2,fresh.2.2.2.2.2,same⟩
  obtain ⟨head,body,desc,payload,cap,rfl⟩ := h
  have saved := Nat.le_trans (cheaper live bill) (Sparse.smallest desc)
  have target := transfer move ok fresh binary payload
  refine ⟨_,⟨_,_,fresh.emits,target,?_,rfl⟩,?_⟩
  · rw [List.length_append] at cap ⊢
    omega
  · simp only [List.length_append,little_length]
    omega

end RCompress.Zstd.Huffman.Reduction
