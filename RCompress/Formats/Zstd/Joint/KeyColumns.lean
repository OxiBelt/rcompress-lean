import RCompress.Formats.Zstd.Joint.KeyOctets

namespace RCompress.Zstd.Joined.Stored.Compact.Layout
open Octets

structure Columns where
  a : ByteArray
  b : ByteArray
  c : ByteArray
  d : ByteArray
  e : ByteArray

theorem cell (a : ByteArray) (i : Nat) : a[i]? = a.data[i]? := rfl

def column (f : Octets → UInt8) (xs : Array Word) :=
  ByteArray.mk (xs.map fun x => f (Octets.split x))

def columns (xs : Array Word) : Columns :=
  ⟨column Octets.a xs,column Octets.b xs,column Octets.c xs,
   column Octets.d xs,column Octets.e xs⟩

def Columns.size (t : Columns) := t.a.size+t.b.size+t.c.size+t.d.size+t.e.size

def joinOctets (a b c d e : Option UInt8) : Option Word := do
  return (Octets.mk (← a) (← b) (← c) (← d) (← e)).merge

def Columns.read (t : Columns) (i : Nat) :=
  joinOctets t.a[i]? t.b[i]? t.c[i]? t.d[i]? t.e[i]?

theorem column_exact (xs : Array Word) (i : Nat) : (columns xs).read i = xs[i]? := by
  simp only [Columns.read,columns,cell,column,Array.getElem?_map]
  cases xs[i]? with
  | none => rfl
  | some q => exact congrArg some (Octets.decode q)

def flat (xs : List Word) := xs.flatMap fun x => (Octets.split x).bytes

def rows (xs : Array Word) := ByteArray.mk (flat xs.toList).toArray

def readRow (a : ByteArray) (i : Nat) :=
  let p := 5*i
  joinOctets a[p]? a[p+1]? a[p+2]? a[p+3]? a[p+4]?

theorem word_byte (xs : List Word) (i : Nat) {k : Nat} (hk : k < 5) :
    (flat xs)[5*i+k]? = xs[i]?.bind (fun x => (Octets.split x).bytes[k]?) := by
  induction xs generalizing i with
  | nil => simp [flat]
  | cons x xs ih =>
    rw [flat,List.flatMap_cons,← flat]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [Octets.size];omega)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [Octets.size];omega),Octets.size,
        show 5*(i+1)+k-5 = 5*i+k by omega,List.getElem?_cons_succ]
      exact ih _

theorem row_exact (xs : Array Word) (i : Nat) : readRow (rows xs) i = xs[i]? := by
  simp only [readRow,rows,cell,List.getElem?_toArray]
  have z := word_byte xs.toList i (k := 0) (by decide)
  rw [Nat.add_zero] at z
  rw [z,word_byte _ _ (k := 1) (by decide),
    word_byte _ _ (k := 2) (by decide),word_byte _ _ (k := 3) (by decide),
    word_byte _ _ (k := 4) (by decide),Array.getElem?_toList]
  cases xs[i]? with
  | none => rfl
  | some q => exact congrArg some (Octets.decode q)

theorem footprint (xs : Array Word) : (rows xs).size = 5*xs.size ∧
    (columns xs).size = 5*xs.size := by
  have bytes (ys : List Word) : (flat ys).length = 5*ys.length := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      rw [flat,List.flatMap_cons,← flat,List.length_append,Octets.size,ih,List.length_cons]
      omega
  constructor
  · change (flat xs.toList).toArray.size = _
    rw [List.size_toArray,bytes,Array.length_toList]
  · simp only [Columns.size,columns,column,← ByteArray.size_data,Array.size_map]
    omega

end RCompress.Zstd.Joined.Stored.Compact.Layout
