import RCompress.Formats.Zstd.Huffman.Alternating.QuoteCorrect

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

def Direct (ws : List Nat) (raw : Bytes) :=
  ∃ n tag packed, 128 ≤ n ∧ LEField 1 n tag ∧ packed.length = (n-127+1)/2 ∧
    ws = (nibbles packed).take (n-127) ∧ raw = tag ++ packed

def FitsDirect (ws : List Nat) :=
  0 < ws.length ∧ ws.length ≤ 128 ∧ ∀ x ∈ ws, x < 16

instance (ws : List Nat) : Decidable (FitsDirect ws) :=
  decidable_of_iff (0 < ws.length ∧ ws.length ≤ 128 ∧ ws.all (fun x => decide (x < 16))) (by
    simp only [FitsDirect,List.all_eq_true,decide_eq_true_eq])

def bytesDirect (ws : List Nat) := 1+(ws.length+1)/2

theorem nibbleSize (xs : Bytes) : (nibbles xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.toNat/16::x.toNat%16::nibbles xs).length = _
    simp only [List.length_cons,ih]
    omega

theorem nibbleLimit (xs : Bytes) : ∀ i ∈ nibbles xs, i < 16 := by
  intro i mem
  obtain ⟨u,_,hit⟩ := List.mem_flatMap.mp mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  have := u.toNat_lt
  omega

variable {ws : List Nat} {raw : Bytes}

theorem Direct.valid (ok : Direct ws raw) : WeightSpec ws raw := by
  unfold Direct at ok
  obtain ⟨n,tag,packed,lo,h,s,eq,e⟩ := ok
  rw [eq,e]
  exact .direct lo h s

theorem Direct.price (ok : Direct ws raw) : FitsDirect ws ∧ raw.length = bytesDirect ws := by
  unfold Direct at ok
  obtain ⟨n,tag,packed,lo,h,s,eq,e⟩ := ok
  rw [eq,e]
  have cap := (leField_iff.mp h).1
  have len : ((nibbles packed).take (n-127)).length = n-127 := by
    rw [List.length_take,nibbleSize];omega
  refine ⟨⟨by omega,by omega,?_⟩,?_⟩
  · exact fun i hit => nibbleLimit _ i ((List.take_sublist ..).subset hit)
  · rw [List.length_append,h.1,bytesDirect,len,s]

theorem direct (ok : FitsDirect ws) : Direct ws (directWeights ws) := by
  obtain ⟨low,high,valid⟩ := ok
  refine ⟨127+ws.length,_,putNibbles ws,by omega,leField_iff.mpr ⟨by omega,rfl⟩,
    by rw [nibble_count];omega,?_,rfl⟩
  rw [Nat.add_sub_cancel_left,nibble_roundtrip ws valid]

end RCompress.Zstd.Huffman.Alternating
