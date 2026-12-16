import RCompress.Formats.Zstd.Templates.Schedule.PlannedFrame

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def cuts (w : Nat) (xs : Bytes) : Nat → List Bytes
  | 0 => [xs]
  | n+1 => xs.take w :: cuts w (xs.drop w) n

def pieces (n : Nat) (xs : Bytes) := cuts (Group.width n) xs (Group.turns xs (Group.width n))
def encode (n : Nat) (xs : Bytes) := frame (pieces n xs)

theorem cuts_spec {w : Nat} (hi : w ≤ 131072) (xs : Bytes) (k : Nat)
    (full : xs.length ≤ (k+1)*w) :
    (cuts w xs k).flatten = xs ∧ (cuts w xs k).length = k+1 ∧ Fits (cuts w xs k) := by
  induction k generalizing xs with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul] at full
    simp [cuts,Fits,Nat.le_trans full hi]
  | succ k ih =>
    rw [Nat.succ_mul] at full
    obtain ⟨eq,len,ok⟩ := ih (xs.drop w) (by rw [List.length_drop];omega)
    rw [cuts,List.flatten_cons,eq,List.take_append_drop,List.length_cons,len]
    exact ⟨rfl,rfl,List.forall_mem_cons.mpr ⟨by rw [List.length_take];omega,ok⟩⟩

theorem split_spec (n : Nat) (xs : Bytes) :
    (pieces n xs).flatten = xs ∧
    (pieces n xs).length = Group.turns xs (Group.width n)+1 ∧
    Fits (pieces n xs) ∧ pieces n xs ≠ [] := by
  obtain ⟨eq,len,ok⟩ := cuts_spec (Nat.min_le_left _ _) xs _ (Group.enough xs n)
  exact ⟨eq,len,ok,List.ne_nil_of_length_pos (len.symm ▸ Nat.succ_pos _)⟩

theorem codec (n : Nat) (xs : Bytes) (rule : WindowRule) (limit : Nat) :
    readSeriesFast (Group.profile rule) limit (encode n xs) =
      if xs.length ≤ limit then some xs else none := by
  obtain ⟨eq,_,ok,live⟩ := split_spec n xs
  rw [encode,roundtrip ok live,eq]

theorem overhead (n : Nat) (xs : Bytes) :
    (encode n xs).length ≤ 6+xs.length+3*(Group.turns xs (Group.width n)+1) ∧
    touches (jobs (pieces n xs)) ≤ (Group.turns xs (Group.width n)+1)*16 := by
  obtain ⟨eq,len,ok,_⟩ := split_spec n xs
  exact ⟨by simpa only [encode,eq,len] using bound ok,by simpa only [len] using workload (pieces n xs)⟩

theorem adjacent (n m : Nat) (xs ys : Bytes) (rule : WindowRule) :
    readSeriesFast (Group.profile rule) (xs.length+ys.length) (encode n xs ++ encode m ys) =
      some (xs++ys) := by
  have sem (w : Nat) (bs : Bytes) : Stream (Group.profile rule) (encode w bs) bs := by
    have h := codec w bs rule bs.length
    rw [ite_eq_left (Nat.le_refl _)] at h
    exact ((Templates.exact ..).mp h).1
  exact (Templates.exact ..).mpr ⟨stream_join (sem n xs) (sem m ys),Nat.le_of_eq List.length_append⟩

end RCompress.Zstd.Templates.Schedule
