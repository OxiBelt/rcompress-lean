import RCompress.Formats.Zstd.Huffman.TreeTraining
import RCompress.Formats.Zstd.LiteralEncode

namespace RCompress.Zstd.Huffman.Training
open Wire PrefixCode

def flat : Book :=
  ⟨List.replicate 256 8,8,by decide +kernel⟩

theorem flat_bill (xs : Bytes) :
    Supported flat.alphabet xs ∧ (Huffman.spell flat.alphabet xs).length = 8*xs.length := by
  have cost (x : UInt8) : width flat.widths x.toNat = 8 := by
    change width (List.replicate 256 8) _ = _
    simp [width,x.toNat_lt,-List.reduceReplicate]
  refine ⟨fun x _ => show 0 < width flat.widths x.toNat by rw [cost];decide,?_⟩
  rw [bits]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [bill,events,List.map_cons,List.sum_cons,cost,List.length_cons] at *
    omega

theorem bitBound (xs : Bytes) :
    (Huffman.spell (book xs).alphabet xs).length ≤ 8*xs.length := by
  have bounds := flat_bill xs
  rw [← bounds.2]
  exact optimal flat (by decide) bounds.1

end RCompress.Zstd.Huffman.Training

namespace RCompress.Zstd.Literals
open Wire Huffman

/-- Partition of literal data, in forward order. The final lane can be shorter. -/
def lane (xs : Bytes) (i : Nat) := (xs.drop (i*chunk xs.length)).take (chunk xs.length)
def fourth (xs : Bytes) := xs.drop (3*chunk xs.length)

theorem join (xs : Bytes) : lane xs 0 ++ lane xs 1 ++ lane xs 2 ++ fourth xs = xs := by
  have next (i : Nat) : lane xs i ++ xs.drop ((i+1)*chunk xs.length) =
      xs.drop (i*chunk xs.length) := by
    rw [lane,Nat.succ_mul,← List.drop_drop,List.take_append_drop]
  rw [List.append_assoc,List.append_assoc,fourth,next 2,next 1,next 0]
  simp

def bodyBits (b : Book) (xs : Bytes) := (spell b.alphabet xs).length
def streamSize (b : Book) (xs : Bytes) := bodyBits b xs / 8 + 1

theorem laneBits (b : Book) (xs : Bytes) :
    bodyBits b (lane xs 0) + bodyBits b (lane xs 1) + bodyBits b (lane xs 2) +
      bodyBits b (fourth xs) = bodyBits b xs := by
  conv => rhs;arg 2;rw [← join xs]
  simp only [bodyBits,spell,List.flatMap_append,List.length_append]

theorem one_size (b : Book) (xs : Bytes) :
    (packStreams b false xs).length = streamSize b xs :=
  Reverse.finish_size _

theorem four_size (b : Book) (xs : Bytes) :
    (packStreams b true xs).length =
      6 + streamSize b (lane xs 0) + streamSize b (lane xs 1) +
        streamSize b (lane xs 2) + streamSize b (fourth xs) := by
  simp only [packStreams,↓reduceIte,writeFour,joinFour,List.length_append,little_length,
    writeStream,Reverse.finish_size,lane,fourth,streamSize,bodyBits]

/-- Exact universal range for four-stream cost relative to one. -/
theorem overhead (b : Book) (xs : Bytes) :
    streamSize b xs + 6 ≤ (packStreams b true xs).length ∧
    (packStreams b true xs).length ≤ streamSize b xs + 9 := by
  rw [four_size]
  unfold streamSize
  have := laneBits b xs
  omega

def binary : Book := ⟨[1,1],1,by decide⟩

theorem bothEnds :
    (packStreams binary true (List.replicate 24 0)).length =
      streamSize binary (List.replicate 24 0) + 6 ∧
    (packStreams binary true (List.replicate 32 0)).length =
      streamSize binary (List.replicate 32 0) + 9 := by
  rw [four_size,four_size]
  simp only [streamSize,bodyBits,Training.bits]
  decide +kernel

/-- Use one stream whenever a size improvement over storage could fit it. -/
def layout (n : Nat) := decide (1024 ≤ n)
def fee (n : Nat) := if n < 1024 then 3 else if n < 16384 then 4 else 5

theorem header_cost (k n m : Nat) (four : Bool) :
    (header k n m four).length = if four then fee (max n m) else 3 := by
  cases four
  · simp [header,pack_length,format,extent]
  · simp only [header,pack_length,List.length_append,low_length,format,extent,fee,↓reduceIte]
    split <;> simp <;> split <;> simp

theorem fee_lower {four : Bool} {n m : Nat} (k : Nat) (legal : Encodable n m four) :
    fee n ≤ (header k n m four).length := by
  rw [header_cost]
  cases four
  · have : n < 1024 ∧ m < 1024 := legal
    simp [fee,this.1]
  · simp only [↓reduceIte,fee]
    split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem store_size (xs : Bytes) : (store xs).length ≤ xs.length + 3 := by
  have small (k n : Nat) : (rawHeader k n).length ≤ 3 := by
    rw [rawHeader];split
    · simp [pack_length]
    split <;> simp [pack_length]
  rw [store]
  split <;> rw [List.length_append]
  · rw [List.length_singleton];have := small 1 xs.length;omega
  · have := small 0 xs.length;omega

theorem useful {xs : Bytes} {m : Nat} (k : Nat) (low : 1024 ≤ xs.length → 6 ≤ m)
    (cap : xs.length ≤ 131072) (better : fee xs.length + m < (store xs).length) :
    Encodable xs.length m (layout xs.length) ∧
    (header k xs.length m (layout xs.length)).length = fee xs.length := by
  have len := store_size xs
  have minimum : 3 ≤ fee xs.length := by unfold fee;split <;> first | omega | (split <;> omega)
  have small : m ≤ xs.length := by omega
  rw [header_cost,Nat.max_eq_left small]
  by_cases big : 1024 ≤ xs.length
  · have min := low (by omega)
    simp [layout,big,Encodable];omega
  · simp only [layout,decide_eq_false big,Encodable,Bool.false_eq_true,↓reduceIte]
    rw [fee,ite_eq_left (by omega)]
    omega

def quote (b : Book) (tree : Nat) (xs : Bytes) :=
  fee xs.length + (tree + (packStreams b (layout xs.length) xs).length)

theorem optimistic {n : Nat} {b : Book} {four : Bool} {xs : Bytes} (k : Nat)
    (valid : Encodable xs.length (n + (packStreams b four xs).length) four) :
    quote b n xs ≤
      (header k xs.length (n + (packStreams b four xs).length) four).length +
        (n + (packStreams b four xs).length) := by
  apply Nat.add_le_add (fee_lower k valid)
  apply Nat.add_le_add (Nat.le_refl _)
  by_cases same : layout xs.length = four
  · rw [same];exact Nat.le_refl _
  cases four with
  | false =>
    have : xs.length < 1024 ∧ _ := valid
    simp [layout,Nat.not_le_of_lt this.1] at same
  | true =>
    have small : layout xs.length = false := Bool.eq_false_iff.mpr same
    rw [small,one_size]
    have := overhead b xs
    omega

theorem usable {xs : Bytes} {b : Book} {n : Nat} (k : Nat)
    (cap : xs.length ≤ 131072) (wins : quote b n xs < (store xs).length) :
    Encodable xs.length (n + (packStreams b (layout xs.length) xs).length) (layout xs.length) ∧
    (header k xs.length (n + (packStreams b (layout xs.length) xs).length)
      (layout xs.length)).length = fee xs.length := by
  apply useful k _ cap wins
  intro le
  have eq : layout xs.length = true := decide_eq_true le
  rw [eq,four_size];omega

end RCompress.Zstd.Literals
