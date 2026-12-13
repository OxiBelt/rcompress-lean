import RCompress.Cost.SparseMinimum
import RCompress.Formats.Zstd.FSE.SparseConverse

namespace RCompress.Zstd.FSE.Sparse
open Huffman Wire PrefixCode

/-- Independent wire competitors. The direct form is unrestricted.
    Compressed descriptions have zero, -1 or positive power counts.
    This preserves the full count and two-state decoding relations. -/
inductive Rival : List Nat → Bytes → Prop where
  | direct {n : Nat} {tag packed : Bytes} : 128 ≤ n → LEField 1 n tag →
    packed.length = (n-127+1)/2 →
    Rival ((nibbles packed).take (n-127)) (tag ++ packed)
  | compressed {n d : Nat} {tag head body : Bytes} {ps : Distribution} {ws : List Nat} :
    n < 128 → LEField 1 n tag → (head ++ body).length = n →
    DescriptionSpec 6 12 ⟨d,ps⟩ head → PowerTable d ps →
    DuoPayload (build d ps) ws body → Rival ws (tag ++ (head ++ body))

variable {ws ks : List Nat} {a b : Bytes} {d : Nat}

theorem Rival.valid (rival : Rival ws a) : WeightSpec ws a := by
  cases rival with
  | direct x y z => exact .direct x y z
  | compressed n t p s _ valid => exact .compressed n t p s valid

theorem lower {i j : Nat} {bs : Bits} (live : ∀ i ∈ ws, Priced d ks i)
    (valid : Dual (machine d ks) i j bs ws) : Dyadic.cost (widths d ks) ws ≤ bs.length := by
  induction valid with
  | final => exact Nat.zero_le _
  | @next i j k x a bs rest step _ ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp live
    rw [List.length_append,first.edge step]
    specialize ih tail
    simp only [Dyadic.cost,Dyadic.charged,bill] at *
    cases rest with
    | nil => simp
    | cons y rest =>
      cases rest with
      | nil => simp
      | cons z rest => simp at ih ⊢;omega

theorem payloadLower (ok : Feasible d (wants ws) ks) (live : ∀ i ∈ ws, i < 12)
    (spec : DescriptionSpec 6 12 (describe d ks) a)
    (valid : DuoPayload (machine d ks) ws b) :
    bytes d (wants ws) ks ≤ (a ++ b).length := by
  obtain ⟨_,i,j,x,y,bs,first,last,bits,rfl⟩ := valid
  have depth : 5 ≤ d := spec.valid.1
  have min := lower (fun s m => wanted ok (by omega) m (live _ m)) bits
  have hdr := smallest spec
  rw [bytes,← header ok,amount _ live,List.length_append,Reverse.finish_size,List.length_append,
    List.length_append,(prefix_iff.mp first).2,(prefix_iff.mp last).2,high_length,high_length]
  change _ ≤ _ + ((d+d+bs.length)/8+1)
  omega

theorem supportedPower {ev : List Demand} (ok : Admissible d ev ks) :
    PowerTable d (distribution d ks) := by
  induction ok with
  | empty | implicitEnd => simp [PowerTable,distribution]
  | hole _ _ _ ih =>
    rw [PowerTable,distribution,List.map_cons,List.forall_mem_cons]
    exact ⟨.inl (by simp [count]),ih⟩
  | @live _ _ _ k pos cap _ ih =>
    rw [PowerTable,distribution,List.map_cons,List.forall_mem_cons]
    refine ⟨?_,ih⟩
    rw [count,ite_eq_right (Nat.ne_of_gt pos)]
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨k,pos,by omega,rfl⟩)

theorem direct (pos : 0 < ws.length) (size : ws.length ≤ 128)
    (valid : ∀ x ∈ ws, x < 12) : Rival ws (directWeights ws) := by
  have spec := Rival.direct (n := 127+ws.length) (packed := putNibbles ws)
    (by omega) (leField_iff.mpr ⟨by omega,rfl⟩) (by rw [nibble_count];omega)
  have good : ∀ x ∈ ws, x < 16 := fun x m => Nat.lt_trans (valid x m) (by decide)
  rw [Nat.add_sub_cancel_left,nibble_roundtrip ws good] at spec
  exact spec

theorem compressed (ok : Feasible d (wants ws) ks) (scope : 5 ≤ d ∧ d ≤ 6)
    (short : ws.length ≤ 255) (got : compressedWeights (describe d ks) ws = some a) :
    Rival ws a := by
  obtain ⟨data,enc,more⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at more
  split at more
  next lt =>
    cases more
    exact .compressed lt (leField_iff.mpr ⟨by omega,rfl⟩) rfl
      (validDesc ok (by simp) scope).emits (supportedPower ok.1)
      (writeDuo_spec (build_size ..) short enc)
  next => contradiction

end RCompress.Zstd.FSE.Sparse
