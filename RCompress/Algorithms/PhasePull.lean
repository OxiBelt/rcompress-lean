import RCompress.Pipeline.PeriodicEffect

namespace RCompress.Brotli.Rolling
open LZ

namespace Snapshot

def next (a : Snapshot) (i : Nat) := if i+1 = a.period then 0 else i+1

def stream (a : Snapshot) (pos : Nat) (out : Buffer) : Nat → Buffer
  | 0 => out
  | n+1 => stream a (a.next pos) (out.push (a.atIndex pos)) n

def pull (a : Snapshot) (offset n : Nat) := stream a (offset%a.period) #[] n

theorem forward (a : Snapshot) (off : Nat) :
    a.next (off%a.period) = (off+1)%a.period := by
  by_cases zero : a.period = 0
  · simp [next,zero]
  · have small := Nat.mod_lt off (Nat.pos_of_ne_zero zero)
    unfold next
    split
    next eq => rw [← Nat.mod_add_mod,eq,Nat.mod_self]
    next ne => rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : off%a.period+1 < a.period)]

theorem streaming (a : Snapshot) (off : Nat) (out : Buffer) (n : Nat) :
    (a.stream (off%a.period) out n).toList = out.toList ++ a.read off n := by
  induction n generalizing off out with
  | zero => simp [stream,read]
  | succ n ih =>
    rw [stream,forward,ih,read,read,List.range'_succ,List.map_cons,Array.toList_push,
      List.append_assoc,List.singleton_append]
    rfl

theorem result (a : Snapshot) (off n : Nat) : (a.pull off n).toList = a.read off n := by
  simp [pull,streaming]

end Snapshot

namespace Source

theorem exactSize (s : Source) : s.bytes.length = s.size := by
  cases s <;> simp [bytes,size,slice,Snapshot.read]

theorem portion (s : Source) (off n : Nat) (ok : off+n ≤ s.size) :
    s.slice off n = (s.bytes.drop off).take n := by
  cases s with
  | plain xs => simp [bytes,slice,size]
  | cycle a len =>
    have lo : off+n ≤ len := ok
    have size (pos count : Nat) : (a.read pos count).length = count := by simp [Snapshot.read]
    change a.read off n = ((a.read 0 len).drop off).take n
    rw [show len = off+(n+(len-off-n)) by omega,Snapshot.split,Nat.zero_add,
      Snapshot.split a off n]
    have dropStart : (a.read 0 off).drop off = [] := List.drop_eq_nil_of_le (Nat.le_of_eq (size ..))
    rw [List.drop_append,dropStart,size,Nat.sub_self,List.drop_zero,List.nil_append]
    rw [List.take_append_of_le_length (by rw [size];omega)]
    exact (List.take_of_length_le (by rw [size];omega)).symm

def buffer (s : Source) (off n : Nat) : Buffer :=
  match s with
  | .plain xs => ((xs.drop off).take n).toArray
  | .cycle a _ => a.pull off n

theorem emit (s : Source) (off n : Nat) : (s.buffer off n).toList = s.slice off n := by
  cases s <;> simp [buffer,slice,Snapshot.result]

def read (s : Source) (off quota : Nat) : Buffer × Nat :=
  let n := min quota (s.size-off)
  (s.buffer off n,off+n)

theorem bounded (s : Source) (off quota : Nat) (fit : off ≤ s.size) :
    let out := s.read off quota
    out.1.toList = (s.bytes.drop off).take quota ∧
    out.1.size = min quota (s.size-off) ∧ out.2 = off+out.1.size ∧ out.2 ≤ s.size := by
  let n := min quota (s.size-off)
  have eq : (s.buffer off n).toList = (s.bytes.drop off).take quota := by
    rw [emit,portion _ _ _ (by unfold n;omega)]
    have len : (s.bytes.drop off).length = s.size-off := by rw [List.length_drop,exactSize]
    unfold n;rw [← len]
    by_cases short : quota ≤ (s.bytes.drop off).length
    · rw [Nat.min_eq_left short]
    · rw [Nat.min_eq_right (by omega),List.take_length,List.take_of_length_le (by omega)]
  have sizeEq := congrArg List.length eq
  rw [Array.length_toList,List.length_take,List.length_drop,exactSize] at sizeEq
  exact ⟨eq,sizeEq,by rw [read];dsimp;unfold n at sizeEq;omega,by dsimp [read];omega⟩

end Source
end RCompress.Brotli.Rolling
