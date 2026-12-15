import RCompress.Formats.Container.PeakOrder

namespace RCompress.Container.Stream.Pressure.Fill
open Wire ByteGrammar Varint.Stream.Terminal

/-- The repeated pointer field and both first-row fields let us add
    up to 24 bytes. Each later row occupies exactly 22 bytes. -/
def later (n : Nat) := (n-11)/22
def slack (n : Nat) := n-(8+22*later n)
def ptrWidth (n : Nat) := 1 + min 8 (slack n)
def lenWidth (n : Nat) := 1 + min 8 (slack n-8)
def zeroWidth (n : Nat) := 1 + (slack n-16)

variable {n : Nat}

theorem exact (lo : 8 ≤ n) :
    1 ≤ ptrWidth n ∧ ptrWidth n ≤ 9 ∧ 1 ≤ lenWidth n ∧ lenWidth n ≤ 9 ∧
    1 ≤ zeroWidth n ∧ zeroWidth n ≤ 9 ∧
    1+zeroWidth n+(ptrWidth n+lenWidth n+4+22*later n) = n := by
  unfold ptrWidth lenWidth zeroWidth slack later
  omega

theorem minimal {k : Nat} (pos : 1 ≤ k) (room : n ≤ 10+22*k) : later n+1 ≤ k := by
  unfold later;omega

theorem room (hi : n < 2^63) : 9+4*later n < 2^63 := by
  unfold later;omega

theorem legal {m x : Nat} (pos : 0 < m) (cap : m ≤ 9) (small : x < 128^m) :
    Varint.field.accepts x (expand m x) :=
  ⟨spelling pos small,by rw [extent];exact cap⟩

abbrev head : Bytes := [3,2,0,0]

def put (w v i : Nat) : Bytes := expand w i ++ (expand v 4 ++ head)

theorem written {w v i : Nat} (wa : 0 < w) (wb : w ≤ 9) (va : 0 < v) (vb : v ≤ 9)
    (fits : i < 128^w) :
    Entry.parser.accepts ⟨i,head⟩ (put w v i) := by
  have small : 4 < 128^v := Nat.lt_of_lt_of_le (by decide : 4 < 128^1)
    (Nat.pow_le_pow_right (by decide : 0 < 128) va)
  exact compose (legal wa wb fits)
    (bind_pure.mpr ⟨head,blob_iff.mpr ⟨_,legal va vb small,rfl⟩,rfl⟩)

theorem length (w v i : Nat) : (put w v i).length = w+v+4 := by
  simp only [put,List.length_append,extent,show head.length = 4 by rfl,Nat.add_assoc]

def records (i : Nat) : Nat → List Entry
  | 0 => []
  | k+1 => ⟨i,head⟩ :: records (i+4) k

def cells (i : Nat) : Nat → Bytes
  | 0 => []
  | k+1 => put 9 9 i ++ cells (i+4) k

theorem regular {i k : Nat} (fits : i+4*k < 2^63) :
    Sequence Entry.parser (records i k) (cells i k) ∧
      (cells i k).length = 22*k := by
  induction k generalizing i with
  | zero => exact ⟨.nil,rfl⟩
  | succ k ih =>
    obtain ⟨rest,len⟩ := ih (i := i+4) (by omega)
    have small : i < 128^9 := by omega
    rw [records,cells,List.length_append,length,len]
    exact ⟨.cons (written (by decide) (by decide) (by decide) (by decide) small) rest,by omega⟩

end RCompress.Container.Stream.Pressure.Fill

namespace RCompress.Container.Stream.Pressure.Fill
open Wire ByteGrammar Varint.Stream.Terminal

def value (n : Nat) : Directory := ⟨0,records 5 (later n+1)⟩

def data (n : Nat) : Bytes := expand (zeroWidth n) 0 ++
  (put (ptrWidth n) (lenWidth n) 5 ++ cells 9 (later n))

variable {n : Nat}

theorem directory (lo : 8 ≤ n) (hi : n < 2^63) :
    (value n).Word (data n) ∧ 1+(data n).length = n := by
  obtain ⟨a,b,c,d,e,f,h⟩ := exact lo
  obtain ⟨seq,len⟩ := regular (room hi)
  have small : 5 < 128^(ptrWidth n) := Nat.lt_of_lt_of_le (by decide : 5 < 128^1)
    (Nat.pow_le_pow_right (by decide : 0 < 128) a)
  exact ⟨⟨_,_,legal e f (Nat.pow_pos (by decide)),.cons (written a b c d small) seq,rfl⟩,
    by rw [data,List.length_append,extent,List.length_append,length,len,← Nat.add_assoc];exact h⟩

theorem rowCap {e : Entry} {bs : Bytes} (raw : Entry.parser.accepts e bs)
    (h : e.head.length = 4) : bs.length ≤ 22 := by
  obtain ⟨_,_,_,first,sub,rfl⟩ := raw
  obtain ⟨_,part,rfl⟩ := bind_pure.mp sub
  obtain ⟨_,second,rfl⟩ := blob_iff.mp part
  have := first.2
  have := second.2
  rw [List.length_append,List.length_append]
  simp only at h;omega

theorem rowsCap {es : List Entry} {xs : Bytes} (raw : Sequence Entry.parser es xs)
    (heads : ∀ e ∈ es, e.head.length = 4) :
    xs.length ≤ 22*es.length := by
  induction raw with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp heads
    have := rowCap h first
    have := ih more
    rw [List.length_append,List.length_cons];omega

theorem optimum {d : Directory} {xs : Bytes} (word : d.Word xs) (len : 1+xs.length = n)
    (pos : d.entries ≠ []) (heads : ∀ e ∈ d.entries, e.head.length = 4) :
    later n+1 ≤ d.entries.length := by
  obtain ⟨a,b,ok,seq,rfl⟩ := word
  have := ok.2
  have := rowsCap seq heads
  rw [List.length_append] at len
  exact minimal (List.length_pos_iff.mpr pos) (by omega)

end RCompress.Container.Stream.Pressure.Fill
