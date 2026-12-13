import RCompress.Cost.LiteralWidth
import RCompress.Formats.Brotli.Bounds

namespace RCompress.Brotli.Write
open Wire Uniform

def bookBits (b : Book) (xs : Bytes) := b.bits.length + (emit b xs).length

def overhead (n : Nat) :=
  (finalHeader n).length + (controls false).length +
  (leaf 704 (tagOf (fillCommand n))).length + (leaf 64 0).length +
  (tailOf (fillCommand n)).length

theorem block_size (b : Book) (xs : Bytes) :
    (block b xs).length = overhead xs.length + bookBits b xs := by
  simp only [block,literalBooks,describe,Book.singleton,List.length_append,overhead,bookBits]
  omega

theorem wire_size (b : Book) (xs : Bytes) :
    (write b xs).length = (overhead xs.length + bookBits b xs + 8)/8 := by
  rw [write,pack_length,List.length_cons,block_size]

theorem smaller {a b : Book} {xs : Bytes} (low : bookBits a xs ≤ bookBits b xs) :
    (write a xs).length ≤ (write b xs).length := by
  rw [wire_size,wire_size];omega

namespace Flat
open Run.FlatCost Run.Collapse PrefixCode

def atDepth (d : Nat) : Book := ⟨Run.FlatCost.header 256 d,high d⟩

def choose (xs : Bytes) := atDepth (depth (symbols xs))
def encode (xs : Bytes) := write (choose xs) xs

def Rival (xs : Bytes) (b : Book) (d : Nat) :=
  0 < d ∧ ∃ c, (prefixCode 256).accepts c b.bits ∧ Run.Aux.Has c (flat d) ∧
    ∀ i ∈ symbols xs, b.Agrees c i

variable {d n : Nat} {b : Book} {xs : Bytes}

theorem valid_book (valid : eligible (symbols xs) d) : Rival xs (atDepth d) d := by
  obtain ⟨lo,hi,safe⟩ := valid
  have enough : 2^d ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have low : d ≤ 15 := by omega
  refine ⟨lo,_,(best lo low enough).2.2.1,(collapse_book lo low).has,?_⟩
  intro i m
  exact ⟨safe i m,by change high d i = if i < 2^d then high d i else [];rw [ite_eq_left (safe i m)]⟩

theorem offered (xs : Bytes) : (choose xs).Sends 256 (symbols xs) := by
  obtain ⟨_,c,book,_,allowed⟩ := valid_book (valid (byte_bound xs))
  exact ⟨c,book,allowed⟩

theorem full (room : fits xs) (ctx : ContextTables) (src : Sources) :
    Stream ctx src false (encode xs) xs := stream room (offered xs) ctx src

theorem decoded (room : fits xs) (s : Standard) (cap : xs.length ≤ n) :
    decompress s n (encode xs) = some xs := roundtrip room (offered xs) s cap

theorem size_of (rival : Rival xs b d) :
    eligible (symbols xs) d ∧ size 256 d ≤ b.bits.length ∧ (emit b xs).length = d*xs.length := by
  obtain ⟨pos,c,book,same,allowed⟩ := rival
  have limit := prefix_limited ((prefixCode 256).run_append book [])
  have active (i : Nat) : c.Active i ↔ i < 2^d := by
    rw [(same i).1,flat,width]
    by_cases hit : i < 2^d <;> simp [hit,pos]
  have pow := Nat.two_pow_pos d
  have last := limit _ ((active (2^d-1)).mpr (by omega))
  have bounds : d ≤ 8 := by
    by_cases small : d ≤ 8
    · exact small
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ d by omega)
    omega
  refine ⟨⟨pos,bounds,fun i m => (active i).mp (allowed i m).1⟩,
    bound pos (by omega) (by omega) same book,?_⟩
  have length (x : UInt8) (m : x ∈ xs) : (b.word x.toNat).length = d := by
    obtain ⟨on,eq⟩ := agreement allowed x m
    rw [eq,(same _).2 on,flat,width,List.getElem?_replicate_of_lt ((active _).mp on)]
    rfl
  rw [emit,List.length_flatMap,List.map_congr_left length,List.map_const',List.sum_replicate_nat,
    Nat.mul_comm]

theorem charge (valid : eligible (symbols xs) d) : bookBits (atDepth d) xs = bits d xs.length := by
  have enough : 2^d ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) valid.2.1
  have known := (best valid.1 (by have := valid.2.1;omega) enough).1
  rw [bookBits,(size_of (valid_book valid)).2.2]
  exact congrArg (· + d*xs.length) known

theorem optimal (rival : Rival xs b d) :
    bookBits (choose xs) xs ≤ bookBits b xs ∧ (encode xs).length ≤ (write b xs).length := by
  obtain ⟨fit,price,amount⟩ := size_of rival
  have shortest := best_width fit
  have len : (symbols xs).length = xs.length := List.length_map _
  rw [len] at shortest
  have low : bookBits (choose xs) xs ≤ bookBits b xs := by
    rw [choose,charge (valid (byte_bound xs))]
    apply Nat.le_trans shortest
    rw [bookBits,amount]
    exact Nat.add_le_add_right price _
  exact ⟨low,smaller low⟩

end Flat
end RCompress.Brotli.Write
