import RCompress.Core.Bytes

/-!
The logical list is in decoder-consumption order. Convert to on-wire
order by reversing the entire useful bit sequence, appending a one-bit
sentinel and then zero padding to the next octet. A multi-bit integer
consumed backwards therefore uses readHigh on the logical list.
-/
namespace RCompress.Zstd.Reverse
open Wire

def finish (bs : Bits) := pack (bs.reverse ++ [true])

def strip : Nat → Bits → Option Bits
  | _, [] => none
  | _, true :: bs => some bs
  | 0, false :: _ => none
  | k+1, false :: bs => strip k bs

def read (xs : Bytes) := strip 7 (unpack xs).reverse

theorem strip_def {k : Nat} {bs data : Bits} :
    strip k bs = some data ↔
      ∃ n ≤ k, bs = List.replicate n false ++ true :: data := by
  constructor
  · intro eq
    induction k generalizing bs with
    | zero =>
      cases bs with
      | nil => contradiction
      | cons b bs =>
        cases b with
        | false => contradiction
        | true => cases eq; exact ⟨0,Nat.le_refl _,rfl⟩
    | succ k ih =>
      cases bs with
      | nil => contradiction
      | cons b bs =>
        cases b with
        | true => cases eq; exact ⟨0,Nat.zero_le _,rfl⟩
        | false =>
          obtain ⟨n,le,rfl⟩ := ih eq
          exact ⟨n+1,Nat.succ_le_succ le,by rw [List.replicate_succ]; rfl⟩
  · rintro ⟨n,le,rfl⟩
    induction n generalizing k with
    | zero => cases k <;> rfl
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ, List.cons_append, strip]
        exact ih (by omega)

theorem read_finish (bs : Bits) : read (finish bs) = some bs := by
  rw [read,finish,unpack_pack,align, List.reverse_append, List.reverse_append,
    List.reverse_reverse, List.reverse_replicate]
  exact strip_def.mpr ⟨_, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 8)),rfl⟩

theorem read_iff {xs : Bytes} {bs : Bits} : read xs = some bs ↔ xs = finish bs := by
  constructor
  · intro got
    obtain ⟨n,le,eq⟩ := strip_def.mp got
    have len := congrArg List.length eq
    simp only [List.length_reverse, unpack_length, List.length_append,
      List.length_replicate, List.length_cons] at len
    have pad : padding (bs.reverse ++ [true]).length = n := by
      simp only [padding,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
      omega
    apply unpack_injective
    rw [finish, unpack_pack, align, pad]
    apply List.reverse_inj.mp
    simpa using eq
  · rintro rfl
    exact read_finish _

theorem finish_size (bs : Bits) : (finish bs).length = bs.length / 8 + 1 := by
  simp [finish,pack_length]
  omega

end RCompress.Zstd.Reverse
