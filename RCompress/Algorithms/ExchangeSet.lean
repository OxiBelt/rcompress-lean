import RCompress.Algorithms.LaneDeltas
import RCompress.Algorithms.Buckets

namespace RCompress.Zstd.Huffman.Exchange
open PrefixCode

/-- A nontrivial exchange across the charged/terminal boundary. -/
structure Trial (b : Book) where
  i : Nat
  j : Nat
  ok : Move b.widths i j
  different : width b.widths i ≠ width b.widths j

namespace Trial

variable {b : Book}

def make (b : Book) (i j : Nat) : Option (Trial b) :=
  if h : Move b.widths i j ∧ width b.widths i ≠ width b.widths j then
    some ⟨i,j,h.1,h.2⟩
  else none

def indexed (b : Book) : Nat → Nat → Option (Trial b) :=
  let a := b.widths.toArray
  let start := a.size-3
  fun i j =>
    let u := a[i]?.getD 0
    let v := a[j]?.getD 0
    if h : 0 < u ∧ 0 < v ∧ i < start ∧ start ≤ j ∧ u ≠ v then
      some ⟨i,j,by
        have c := h
        simp only [u,v,start,a,List.getElem?_toArray,List.size_toArray] at c
        exact ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1⟩, by
        simpa only [u,v,a,List.getElem?_toArray,width] using h.2.2.2.2⟩
    else none

theorem index_eq (b : Book) : indexed b = make b := by
  funext i j
  simp only [indexed,make,List.getElem?_toArray,List.size_toArray]
  split
  next h =>
    rw [dite_eq_left ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩]
  next h =>
    rw [dite_eq_right (fun v => h ⟨v.1.left,v.1.right,v.1.paid,v.1.free,v.2⟩)]

def all (b : Book) : List (Trial b) :=
  let n := b.widths.length-3
  let f := indexed b
  (List.range' n 3).flatMap fun j => (List.range n).filterMap (f · j)

theorem present (x : Trial b) : x ∈ all b := by
  rw [all,index_eq]
  have bound := width_pos x.ok.right
  have free := x.ok.free
  exact List.mem_flatMap.mpr ⟨x.j,List.mem_range'_1.mpr (by omega),
    List.mem_filterMap.mpr ⟨x.i,List.mem_range.mpr x.ok.paid,
      by rw [make,dite_eq_left ⟨x.ok,x.different⟩]⟩⟩

theorem trials (b : Book) : (all b).length ≤ 3*(b.widths.length-3) := by
  rw [all,index_eq]
  let n := b.widths.length-3
  have limit (js : List Nat) :
      (js.flatMap fun j => (List.range n).filterMap (make b · j)).length ≤ js.length*n := by
    induction js with
    | nil => simp
    | cons j js ih =>
      have := List.length_filterMap_le (make b · j) (List.range n)
      rw [List.length_range] at this
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  have bound := limit (List.range' n 3)
  rw [List.length_range'] at bound
  exact bound

/-- Ten useful width codes at each of up to three terminal indices.
    Delete the terminal symbol's own width from 1..11. -/
def code (u v : Nat) := if u < v then u-1 else u-2
def key (x : Trial b) :=
  10*(x.j - (b.widths.length-3)) + code (width b.widths x.i) (width b.widths x.j)

theorem bounded (cap : b.depth ≤ 11) (x : Trial b) :
    0 < width b.widths x.i ∧ width b.widths x.i ≤ 11 ∧
    0 < width b.widths x.j ∧ width b.widths x.j ≤ 11 := by
  have u := x.ok.left
  have v := x.ok.right
  exact ⟨u,Nat.le_trans ((width_spec u).depth_le b.ok) cap,v,
    Nat.le_trans ((width_spec v).depth_le b.ok) cap⟩

theorem narrow (cap : b.depth ≤ 11) (x : Trial b) :
    code (width b.widths x.i) (width b.widths x.j) < 10 := by
  have := bounded cap x
  have := x.different
  unfold code;split <;> omega

theorem range (cap : b.depth ≤ 11) (x : Trial b) : x.key < 30 := by
  have := narrow cap x
  have := width_pos x.ok.right
  unfold key;omega

theorem same (cap : b.depth ≤ 11) {x y : Trial b} (eq : x.key = y.key) :
    x.j = y.j ∧ width b.widths x.i = width b.widths y.i := by
  have a := x.ok.free
  have c := y.ok.free
  have := narrow cap x
  have := narrow cap y
  unfold key at eq
  have last : x.j = y.j := by omega
  have diff := y.different
  have := bounded cap x
  have := bounded cap y
  have := x.different
  rw [last] at eq this
  refine ⟨last,?_⟩
  unfold code at eq
  split at eq <;> split at eq <;> omega

def policy (b : Book) (o : Summary) : Buckets.Policy (Trial b) :=
  let a := b.widths.toArray
  let start := a.size-3
  ⟨30,fun x => 10*(x.j-start)+code (a[x.i]?.getD 0) (a[x.j]?.getD 0),fun t => o.price t.i t.j⟩

theorem policy_key (b : Book) (o : Summary) : (policy b o).key = key := by
  funext x
  simp only [policy,List.getElem?_toArray,List.size_toArray,key,width]

def survivors (b : Book) (o : Summary) := Buckets.compact (policy b o) (all b)

theorem work (b : Book) (o : Summary) : (survivors b o).length ≤ 30 :=
  Buckets.bound ..

end Trial
end RCompress.Zstd.Huffman.Exchange
