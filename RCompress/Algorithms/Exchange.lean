import RCompress.Formats.Zstd.LiteralEngine

namespace RCompress.Zstd.Huffman.Exchange
open PrefixCode

def swap (ls : List Nat) (i j : Nat) := (ls.set i (width ls j)).set j (width ls i)

structure Move (ls : List Nat) (i j : Nat) : Prop where
  left : 0 < width ls i
  right : 0 < width ls j
  paid : i < ls.length - 3
  free : ls.length - 3 ≤ j

variable {ls : List Nat} {i j : Nat}

@[simp] theorem size (ls : List Nat) (i j : Nat) : (swap ls i j).length = ls.length := by
  simp [swap]

theorem Move.different (ok : Move ls i j) : i ≠ j :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le ok.paid ok.free)

theorem Move.atIndex (ok : Move ls i j) (x : Nat) :
    width (swap ls i j) x = if i = x then width ls j else if j = x then width ls i else width ls x := by
  by_cases a : i = x
  · subst x
    simp [swap,width,ok.different.symm,width_pos ok.left]
  by_cases b : j = x
  · subst x
    simp [swap,width,a,width_pos ok.right]
  · simp [swap,width,a,b]

theorem Move.live (ok : Move ls i j) (x : Nat) :
    0 < width (swap ls i j) x ↔ 0 < width ls x := by
  rw [ok.atIndex]
  split
  next eq => subst x;simp [ok.left,ok.right]
  split
  next eq => subst x;simp [ok.left,ok.right]
  rfl

theorem Move.perm (ok : Move ls i j) : (swap ls i j).Perm ls := by
  apply List.perm_iff_count.mpr
  intro x
  have a := width_pos ok.left
  have b := width_pos ok.right
  have inside : j < (ls.set i (width ls j)).length := by simpa
  rw [swap,List.count_set inside,List.getElem_set_ne ok.different,List.count_set a]
  simp only [width,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some]
  by_cases left : ls[i] = x
  · have pos := List.count_pos_iff.mpr (left ▸ List.getElem_mem a : x ∈ ls)
    simp [left];omega
  · simp [left]

instance (ls : List Nat) (i j : Nat) : Decidable (Move ls i j) :=
  decidable_of_iff (0 < width ls i ∧ 0 < width ls j ∧ i < ls.length - 3 ∧ ls.length - 3 ≤ j)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.left,h.right,h.paid,h.free⟩⟩

theorem sameCapacity {as bs : List Nat} (eq : as.Perm bs) (n : Nat) :
    used as n = used bs n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [used,used,ih,eq.count_eq]

variable {b : Book}

def update (b : Book) {i j : Nat} (h : Move b.widths i j) : Book :=
  ⟨swap b.widths i j,b.depth,by
    rw [Fits,sameCapacity h.perm]
    exact ⟨b.ok.1,fun k m => b.ok.2 k (h.perm.mem_iff.mp m)⟩⟩

theorem support {xs : Bytes} (h : Move b.widths i j) (live : Supported b.alphabet xs) :
    Supported (update b h).alphabet xs :=
  fun x m => (h.live _).mpr (live x m)

theorem complete {xs : Bytes} (many : Training.varied xs)
    (h : Move (Training.book xs).widths i j) :
    let changed := update (Training.book xs) h
    Complete (Training.spell changed.widths changed.depth) changed.widths changed.depth := by
  let b := Training.book xs
  let changed := update b h
  have eq : changed.widths.Perm b.widths := h.perm
  have bound := (Training.complete many).capacity
  have max : b.depth ∈ b.widths := (Training.peak (Training.notEmpty xs)).1
  have sz : changed.widths.length = b.widths.length := eq.length_eq
  have above : 0 < width b.widths (b.widths.length-1) := by
    obtain ⟨i,m,_⟩ := Training.distinct many
    apply Training.live.mpr
    change (Training.lengths xs).length-1 ∈ _
    rw [Training.exact_size,Training.extent,Nat.add_sub_cancel]
    exact (Training.peak (List.ne_nil_of_mem m)).1
  have last : 0 < width changed.widths (changed.widths.length-1) := by
    rw [sz];exact (h.live _).mpr above
  have full : used changed.widths changed.depth = 2^changed.depth :=
    (sameCapacity eq b.depth).trans bound.2.1
  exact Training.express full (eq.mem_iff.mpr max) changed.ok.2 (Training.cap xs)
    (sz ▸ bound.2.2) last

end RCompress.Zstd.Huffman.Exchange
