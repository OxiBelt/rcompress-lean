import RCompress.Prefix.ProfileMinimum
import RCompress.Prefix.CountLookup

namespace RCompress.PrefixCode.Threshold.Direct
open Zstd.Huffman Enumerate

/-- Directly representable with 1 through 128 explicit nibbles
    and one implicit final weight. -/
def Available (book : Book) :=
  ∃ ws : List Nat, 0 < ws.length ∧ ws.length ≤ 128 ∧
    (∀ x ∈ ws, x < 16) ∧ Complete ws book.widths book.depth

theorem wire {book : Book} (ok : Available book) : ∃ data, BookSpec book data := by
  obtain ⟨ws,pos,cap,small,done⟩ := ok
  exact ⟨directWeights ws,ws,direct_spec pos cap small,done⟩

variable {xs : List Nat}

theorem legal {book : Book} (ok : Available book) : Legal 10 1 127 (profile book.widths) := by
  obtain ⟨_,spec⟩ := wire ok
  have small := from_book spec
  obtain ⟨ws,_,cap,_,done⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,shape⟩ := done
  have budget : book.widths.length ≤ 129 := by rw [shape]; simp; omega
  obtain ⟨p,h⟩ := trace_bound small (k := 0) (r := 10) (by decide)
  have le : Numerals.deep book.widths 1 ≤ 129 := Nat.le_trans List.countP_le_length budget
  rw [show openAt book.widths 0 = 1 by rfl] at p h
  rw [Nat.zero_add] at h
  exact ⟨trace_count ..,p,by unfold profile; omega⟩

theorem reachable (valid : Legal 10 1 127 xs) :
    ∃ book, Available book ∧ profile book.widths = xs := by
  have wider : Legal 10 1 254 xs := ⟨valid.1,valid.2.1,Nat.le_trans valid.2.2 (by decide)⟩
  obtain ⟨book,eq,done,code⟩ := canonical wider
  have len : (Training.spell book.widths book.depth).length =
      1 + xs.sum := by
    rw [Training.spell,List.length_map,List.length_dropLast,eq,realize,length_widths valid.2.1]
    omega
  have budget := valid.2.2
  have live := (Dyadic.mass_limit done).1
  exact ⟨book,⟨_,by omega,by omega,fun i m => Nat.lt_trans (live i m) (by decide),done⟩,code⟩

def field (ws : List Nat) := BitVec.ofNat 32 (Enumerate.rank 127 (profile ws))

theorem roundtrip {book : Book} (ok : Available book) :
    unrank 10 1 127 (field book.widths).toNat = profile book.widths := by
  obtain ⟨bound,back⟩ := encode (legal ok)
  rw [Series.direct_count] at bound
  rw [field,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),back]

theorem minimum {n : Nat} (store : Book → BitVec n)
    (preserved : ∀ a b, Available a → Available b → store a = store b →
      ∀ bs, (a.alphabet.parse bs).isSome = (b.alphabet.parse bs).isSome) :
    32 ≤ n := by
  let rep := fun x : Signatures 127 => (reachable x.property).choose
  have real (x : Signatures 127) : Available (rep x) ∧ profile (rep x).widths = x.val :=
    (reachable x.property).choose_spec
  have injective : ∀ x y : Signatures 127, (store (rep x)).toNat = (store (rep y)).toNat →
      x = y := by
    intro x y same
    obtain ⟨vx,hx⟩ := real x
    obtain ⟨vy,hy⟩ := real y
    obtain ⟨_,a⟩ := wire vx
    obtain ⟨_,b⟩ := wire vy
    have obs := preserved _ _ vx vy (BitVec.eq_of_toNat_eq same)
    exact Subtype.ext (hx.symm.trans (((same_language a b).mp obs).trans hy))
  have need : 3105072736 ≤ 2^n :=
    (numbers 127 3105072736 (by decide) Series.direct_count).minimum _
      injective _ (fun x => (store (rep x)).isLt)
  by_cases le : n ≤ 31
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) le; omega
  · omega

end RCompress.PrefixCode.Threshold.Direct
