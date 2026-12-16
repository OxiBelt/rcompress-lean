import RCompress.Algorithms.Waves.SuffixBitmap

namespace RCompress.LZ.Wave.Local.Skip

/-- Absolute position indexes the ring. An inactive slot can hold stale data. -/
structure Cache (α : Type) where
  rows : Array (List α)
  marks : Nat
  deriving BEq, Repr

namespace Cache
variable {α : Type} (q : Cache α)

def init (w : Nat) : Cache α := ⟨Array.replicate w [],0⟩

def live (d : Nat) := q.marks.testBit (d-1)

def raw (t d : Nat) := q.rows[(t-d)%q.rows.size]?.getD []

def read (t d : Nat) := if q.live d then q.raw t d else []

def put (t : Nat) (v : List α) : Cache α :=
  ⟨if v.isEmpty then q.rows else q.rows.setIfInBounds (t%q.rows.size) v,
   (2*q.marks+Marked.bit v)%2^q.rows.size⟩

theorem fixed (t : Nat) (v : List α) : (q.put t v).rows.size = q.rows.size := by
  simp only [put]
  split
  · rfl
  · exact Array.size_setIfInBounds ..

theorem space (t : Nat) (v : List α) : (q.put t v).marks < 2^q.rows.size :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem mark (t : Nat) (v : List α) (pos : 0 < q.rows.size) :
    (q.put t v).live 1 = !v.isEmpty :=
  Marked.newest ⟨⟨q.rows,0⟩,q.marks⟩ v pos

theorem prior (t : Nat) (v : List α) {d : Nat} (pos : 0 < d) (room : d < q.rows.size) :
    (q.put t v).live (d+1) = q.live d :=
  Marked.prior ⟨⟨q.rows,0⟩,q.marks⟩ v pos room

theorem recent (t : Nat) (v : List α) (pos : 0 < q.rows.size) :
    (q.put t v).read (t+1) 1 = v := by
  rw [read,mark _ _ _ pos]
  cases v with
  | nil => rfl
  | cons a xs =>
    simp only [List.isEmpty_cons,Bool.not_false,ite_true,raw,fixed,Nat.add_sub_cancel]
    simp [put,Nat.mod_lt t pos]

theorem different {d t w : Nat} (pos : 0 < d) (room : d < w) (seen : d ≤ t) :
    (t-d)%w ≠ t%w := by
  have plus := Nat.mod_add_mod_eq (a := t-d) (b := d) (c := w)
  rw [Nat.sub_add_cancel seen,Nat.mod_eq_of_lt room] at plus
  split at plus <;> omega

theorem previous (t : Nat) (v : List α) {d : Nat}
    (pos : 0 < d) (seen : d ≤ t) (room : d < q.rows.size) :
    (q.put t v).read (t+1) (d+1) = q.read t d := by
  rw [read,read,prior q t v pos room,raw,raw,fixed,Nat.succ_sub_succ_eq_sub]
  simp only [put]
  by_cases empty : v.isEmpty
  · rw [ite_eq_left empty]
  · rw [ite_eq_right empty,Array.getElem?_setIfInBounds_ne (different pos room seen).symm]

end Cache
end RCompress.LZ.Wave.Local.Skip
