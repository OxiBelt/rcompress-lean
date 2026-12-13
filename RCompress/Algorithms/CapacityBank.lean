import RCompress.Cost.BankLimit

namespace RCompress.Zstd.Huffman.Dyadic
open PrefixCode

/-- Demote exactly one of the six low nonzero weights.
    Charge the last two symbols only for their two initial FSE states. -/
def slot (i : Nat) := [3,3,3,3,3,3,3,4,5,5,5,5].set i 4

def basis : List Nat := [3,3,3,3,3,3,3,4,5,5,5,5]

def Index (i : Nat) := 1 ≤ i ∧ i ≤ 6

theorem fixed {i : Nat} (h : Index i) : Full (slot i) ∧ (describe (slot i)).bytes.length = 6 := by
  have all : ∀ j : Fin 6,
      let ls := slot (j.val+1)
      ls.length = 12 ∧ ls.all (fun k => 0 < k && k ≤ 5) = true ∧
      used ls 5 = 2^5 ∧ (describe ls).bytes.length = 6 := by decide +kernel
  unfold Index at h
  have result := all ⟨i-1,by omega⟩
  dsimp only at result
  rw [Nat.sub_add_cancel h.1] at result
  exact ⟨⟨result.1,by simpa using result.2.1,result.2.2.1⟩,result.2.2.2⟩

def choose (hist : List Nat) (i j : Nat) :=
  if width hist i ≤ width hist j then i else j

def rare (hist : List Nat) : Nat :=
  [2,3,4,5,6].foldl (choose hist) 1

theorem best (hist : List Nat) : Index (rare hist) ∧
    ∀ i, Index i → width hist (rare hist) ≤ width hist i := by
  have take (init : Nat) (xs : List Nat) :
      xs.foldl (choose hist) init ∈ init :: xs ∧
      ∀ i ∈ init :: xs, width hist (xs.foldl (choose hist) init) ≤ width hist i := by
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      have pick : (choose hist init x = init ∨ choose hist init x = x) ∧
          width hist (choose hist init x) ≤ width hist init ∧
          width hist (choose hist init x) ≤ width hist x := by
        unfold choose;split <;> omega
      rw [List.foldl_cons]
      obtain ⟨mem,low⟩ := ih (choose hist init x)
      constructor
      · simp only [List.mem_cons] at mem ⊢
        rcases mem with eq|mem
        · rw [eq]; exact pick.1.imp_right Or.inl
        · exact Or.inr (Or.inr mem)
      · intro i hi
        have le := low _ List.mem_cons_self
        rcases List.mem_cons.mp hi with rfl|hi
        · exact Nat.le_trans le pick.2.1
        rcases List.mem_cons.mp hi with rfl|hi
        · exact Nat.le_trans le pick.2.2
        exact low _ (List.mem_cons_of_mem _ hi)
  obtain ⟨mem,le⟩ := take 1 [2,3,4,5,6]
  change rare hist ∈ _ at mem
  simp at mem
  unfold Index
  exact ⟨by omega,fun i h => le i (by simp;omega)⟩

variable {ws widths : List Nat} {d i : Nat}

def small (ws : List Nat) := slot (rare (histogram 7 (charged ws)))

theorem small_ok (ws : List Nat) : Full (small ws) ∧ (describe (small ws)).bytes.length = 6 :=
  fixed (best _).1

theorem price {x : Nat} (h : Index i) :
    width (slot i) x = width basis x + if (x == i) then 1 else 0 := by
  have set : width basis i = 3 := by
    unfold Index at h
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  change width (basis.set i 4) x = _
  by_cases same : x = i
  · subst x
    have bound : i < basis.length := by unfold Index at h;change i < 12;omega
    rw [set]
    simp [width,bound]
  · simp [width,same,Ne.symm same]

theorem tariff (h : Index i) (xs : List Nat) :
    bill (slot i) xs = bill basis xs + xs.count i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [bill,List.map_cons,List.sum_cons,price h,List.count_cons] at *
    omega

theorem small_min (h : Index i) : cost (small ws) ws ≤ cost (slot i) ws := by
  let hist := histogram 7 (charged ws)
  obtain ⟨index,low⟩ := best hist
  have le := low i h
  unfold hist at le
  rw [frequency _ (show rare (histogram 7 (charged ws)) < 7 from Nat.lt_succ_of_le index.2),
    frequency _ (Nat.lt_succ_of_le h.2)] at le
  rw [cost,cost,small,tariff index,tariff h]
  exact Nat.add_le_add (Nat.le_refl _) le

theorem certificate (xs : List Nat) (live : ∀ x ∈ xs, x < 12) :
    bill (slot 1) xs + 2*bill (slot 2) xs + 4*bill (slot 3) xs +
      8*bill (slot 4) xs + 16*bill (slot 5) xs + 32*bill (slot 6) xs ≤
        189*xs.length + Huffman.total xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨lt,tail⟩ := List.forall_mem_cons.mp live
    have entry : ∀ k : Fin 12,
        width (slot 1) k + 2*width (slot 2) k + 4*width (slot 3) k +
          8*width (slot 4) k + 16*width (slot 5) k + 32*width (slot 6) k ≤
        189 + weightMass k := by decide +kernel
    have elem := entry ⟨x,lt⟩
    specialize ih tail
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons,Huffman.total] at elem ih ⊢
    omega

theorem mass_limit (ok : Complete ws widths d) :
    (∀ i ∈ ws, i < 12) ∧ ws.length ≤ 255 ∧ Huffman.total (charged ws) ≤ 2047 := by
  obtain ⟨_,depth,short,_,lo,_,_,_,live,_⟩ := ok
  refine ⟨fun i m => ?_,short,?_⟩
  · have := live i (List.mem_append_left _ m);omega
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) depth
  have split : Huffman.total ws = Huffman.total (charged ws) +
      Huffman.total (ws.drop (ws.length-2)) := by
    unfold Huffman.total charged
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  omega

theorem tree_bound (ok : Complete ws widths d) : cost (small ws) ws ≤ 791 := by
  obtain ⟨live,short,cap⟩ := mass_limit ok
  have size := length short
  have all := certificate _ (legal live)
  have c (j : Nat) (h : Index j) : cost (small ws) ws ≤ bill (slot j) (charged ws) :=
    small_min h
  have := c 1 ⟨by decide,by decide⟩
  have := c 2 ⟨by decide,by decide⟩
  have := c 3 ⟨by decide,by decide⟩
  have := c 4 ⟨by decide,by decide⟩
  have := c 5 ⟨by decide,by decide⟩
  have := c 6 ⟨by decide,by decide⟩
  omega

theorem tree_payload (ok : Complete ws widths d) : size (small ws) ws ≤ 107 := by
  rw [size,(small_ok ws).2]
  have := tree_bound ok;omega

end RCompress.Zstd.Huffman.Dyadic
