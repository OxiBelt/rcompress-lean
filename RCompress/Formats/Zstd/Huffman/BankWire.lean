import RCompress.Cost.CapacityLimit

namespace RCompress.Zstd.Huffman.Dyadic
open Wire FSE

theorem positive_counts {n : Nat} {ps : Distribution} {body : Bits}
    (valid : Counts n ps body) (pos : ∀ p ∈ ps, p ≠ 0) : body = putCounts n ps := by
  induction valid with
  | done => rw [putCounts]
  | @nonzero n x a b ps _ _ head _ ih =>
    obtain ⟨nz,tail⟩ := List.forall_mem_cons.mp pos
    have eq := (bounded_encoding (Nat.zero_lt_succ _)).mp head
    have inv : (frequency x+1).toNat = x := by simp [frequency]
    rw [putCounts,ite_eq_right nz,inv,ih tail,eq.2]
  | @skip _ extra a b c ps _ _ _ _ _ =>
    exact False.elim (pos 0 (by simp [List.replicate_succ]) rfl)

variable {ls ws : List Nat} {a b : Bytes}

theorem sameHeader (spec : DescriptionSpec 6 12 (describe ls) a) :
    a.length = (describe ls).bytes.length := by
  obtain ⟨first,body,pad,start,_,_,_,_,counts,cap,bits⟩ := spec
  have live : ∀ p ∈ (describe ls).weights, p ≠ 0 := by
    intro p m
    have mem : p ∈ (distribution ls).filter (· != 0) := by rw [count];exact m
    exact bne_iff_ne.mp (List.mem_filter.mp mem).2
  rw [positive_counts counts live] at bits
  have sz := congrArg List.length bits
  rw [unpack_length,List.length_append,List.length_append,(field_iff.mp start).2,low_length] at sz
  rw [Description.bytes,pack_length,List.length_append,low_length];omega

theorem lower {i j : Nat} {bs : Bits} (ok : Full ls) (live : ∀ i ∈ ws, i < 12)
    (valid : Dual (machine ls) i j bs ws) : cost ls ws ≤ bs.length := by
  induction valid with
  | final => exact Nat.zero_le _
  | @next i j k x a bs rest step _ ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp live
    rw [List.length_append,edge ok first step]
    specialize ih tail
    simp only [cost,charged,PrefixCode.bill] at *
    cases rest with
    | nil => simp
    | cons y rest =>
      cases rest with
      | nil => simp
      | cons z rest => simp at ih ⊢;omega

theorem payloadLower (ok : Full ls) (live : ∀ i ∈ ws, i < 12)
    (spec : DescriptionSpec 6 12 (describe ls) a)
    (valid : DuoPayload (machine ls) ws b) :
    size ls ws ≤ (a ++ b).length := by
  obtain ⟨_,i,j,x,y,bs,head,tail,bits,rfl⟩ := valid
  have min := lower ok live bits
  rw [size,List.length_append,sameHeader spec,Reverse.finish_size,List.length_append,
    List.length_append,(prefix_iff.mp head).2,(prefix_iff.mp tail).2,high_length,high_length]
  change _ ≤ _ + ((5+5+bs.length)/8+1)
  omega

theorem difficult (ok : Full ls)
    (spec : DescriptionSpec 6 12 (describe ls) a)
    (valid : DuoPayload (machine ls) hard b) : 107 ≤ (a ++ b).length :=
  Nat.le_trans (tree_minimax ok).2 (payloadLower ok (mass_limit actual).1 spec valid)

def winner (ws : List Nat) := pair (small ws) (train ws) ws

theorem bestWire (ws : List Nat) :
    Full (winner ws) ∧ size (winner ws) ws = min (size (small ws) ws) (size (train ws) ws) :=
  ⟨pair_ok (small_ok ws).1 (train_ok ws) ws,pair_min ..⟩

/-- The one-symbol case uses direct nibbles. Price each legal spelling
    before emitting any of the descriptions or alternating transitions. -/
def send (ws : List Nat) : Bytes :=
  if ws.length ≤ 1 then directWeights ws
  else
    let ls := winner ws
    if ws.length ≤ 128 ∧ (ws.length+1)/2 ≤ size ls ws then directWeights ws
    else (compressedWeights (describe ls) ws).getD []

def budget (ws : List Nat) :=
  if ws.length ≤ 1 then (ws.length+1)/2
  else if ws.length ≤ 128 then min ((ws.length+1)/2) (size (winner ws) ws)
  else size (winner ws) ws

variable {widths : List Nat} {d : Nat}

theorem send_spec (ok : Complete ws widths d) :
    WeightSpec ws (send ws) ∧ (send ws).length = 1 + budget ws ∧ budget ws ≤ 107 := by
  obtain ⟨live,short,_⟩ := mass_limit ok
  have nonempty : 0 < ws.length := by
    have enough := ok.2.2.2.1
    cases ws with
    | nil => exact False.elim (Nat.not_le_of_lt (Nat.two_pow_pos _) enough)
    | cons => simp
  have direct (h : ws.length ≤ 128) :=
    direct_spec nonempty h (fun x m => Nat.lt_trans (live x m) (by decide : 12 < 16))
  have count : (directWeights ws).length = 1 + (ws.length+1)/2 := by
    rw [directWeights,List.length_append,little_length,nibble_count]
  have cap : size (winner ws) ws ≤ 107 := by
    rw [(bestWire ws).2];exact Nat.le_trans (Nat.min_le_left ..) (tree_payload ok)
  rw [send,budget]
  split
  · exact ⟨direct (by omega),count,by omega⟩
  · obtain ⟨_,hit,len,out⟩ := compressed (bestWire ws).1 live (by omega) short (by omega : size (winner ws) ws < 128)
    dsimp only
    split
    · rw [count];exact ⟨direct (by omega),by split <;> omega,by split <;> omega⟩
    · rw [hit,Option.getD_some,len]
      exact ⟨out,by split <;> omega,by split <;> omega⟩

theorem hardest : (send hard).length = 108 := by
  have bound := (send_spec actual).2
  have len := bound.1
  have limit := bound.2
  have n : hard.length = 255 := by decide +kernel
  have low := (tree_minimax (bestWire hard).1).2
  rw [budget,n,ite_eq_right (by decide),ite_eq_right (by decide)] at len limit
  omega

end RCompress.Zstd.Huffman.Dyadic
