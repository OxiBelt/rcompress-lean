import RCompress.Formats.Brotli.Resume.Normal

namespace RCompress.Brotli.Raw
open Wire Resume

def split (bs : Bits) := (bs.take (bs.length%8),groups (bs.drop (bs.length%8)))

def form (pad : Bits) (xs : Bytes) := pad ++ unpack xs

def valid (pad : Bits) := pad = List.replicate pad.length false

instance (pad : Bits) : Decidable (valid pad) := by unfold valid;infer_instance

theorem split_ok (bs : Bits) : (split bs).1.length < 8 ∧ bs = form (split bs).1 (split bs).2 := by
  have yes : (bs.drop (bs.length%8)).length %8 = 0 := by rw [List.length_drop];omega
  simp only [split,form,List.length_take,unpack_groups _ yes,List.take_append_drop,and_true];omega

theorem more (pad : Bits) (xs ys : Bytes) : form pad xs ++ unpack ys = form pad (xs++ys) := by
  rw [form,form,unpack_append,List.append_assoc]

theorem raw (n : Nat) (xs : Bytes) :
    Deflate.Stored.readRaw n (unpack xs) =
      if n ≤ xs.length then some (xs.take n,unpack (xs.drop n)) else none := by
  split
  next le =>
    refine Deflate.Stored.raw_iff.mpr ⟨by simp [Nat.min_eq_left le],?_⟩
    rw [← unpack_append,List.take_append_drop]
  next no =>
    simp [Deflate.Stored.readRaw]
    omega

theorem phase {pad : Bits} (xs : Bytes) (small : pad.length < 8) :
    padding (8-(form pad xs).length%8) = pad.length := by
  rw [form,List.length_append,unpack_length,padding];omega

theorem aligned {pad : Bits} (n : Nat) (xs : Bytes) (small : pad.length < 8) :
    (alignedLiteral (8-(form pad xs).length%8) n).run (form pad xs) =
      if valid pad ∧ n ≤ xs.length then some (xs.take n,unpack (xs.drop n)) else none := by
  simp only [alignedLiteral,phase xs small]
  simp only [form,Grammar.take,List.take_left,List.drop_left,
    ↓reduceIte,Option.bind_eq_bind,Option.bind_some,raw,valid]
  repeat' first | rfl | split | grind

def rawKind (keep : Bool) (n : Nat) := if keep then Kind.raw n else .metadata n

def put (keep : Bool) (h : History) (xs : Bytes) := if keep then h.put xs else h

def pending (keep : Bool) (e : Environment) (h : History) (f : Bool) (n : Nat) :=
  Stage.payload e h f (rawKind keep n)

theorem readRaw (keep : Bool) (e : Environment) (h : History) (f : Bool) (n : Nat)
    {pad : Bits} (xs : Bytes) (small : pad.length < 8) :
    read (pending keep e h f n) (form pad xs) =
      if valid pad ∧ n ≤ xs.length then
        some (after e (put keep h (xs.take n)) f,unpack (xs.drop n))
      else none := by
  cases keep <;> simp only [pending,rawKind,Bool.false_eq_true,↓reduceIte,put] <;>
    simp only [Resume.read,Resume.readAt,aligned n xs small] <;> split <;> rfl

end RCompress.Brotli.Raw
