import RCompress.Cost.SparsePrice

namespace RCompress.Zstd.FSE.Sparse
open Huffman PrefixCode Wire

/-- A constraint directly on transmitted integer frequencies. Both
    signs of unit mass are allowed. -/
def PowerTable (d : Nat) (ps : Distribution) :=
  ∀ x ∈ ps, x = 0 ∨ x = -1 ∨ ∃ k, 0 < k ∧ k ≤ d ∧ x = Int.ofNat (2^(d-k))

variable {n d : Nat} {ps : Distribution} {ev : List Demand} {ks ws : List Nat}

theorem represent (ok : PowerTable d ps) :
    ∃ ks, distribution d ks = ps ∧ ∀ x ∈ ks, x ≤ d+1 := by
  induction ps with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨ks,eq,range⟩ := ih tail
    have tag : ∃ k ≤ d+1, count d k = x := by
      rcases head with rfl|rfl|⟨k,lo,hi,rfl⟩
      · exact ⟨0,Nat.zero_le _,by simp [count]⟩
      · exact ⟨d+1,Nat.le_refl _,by simp [count]⟩
      · exact ⟨k,by omega,by rw [count,ite_eq_right (by omega),ite_eq_right (by omega)]⟩
    obtain ⟨k,bound,rfl⟩ := tag
    exact ⟨k::ks,congrArg (count d k :: ·) eq,List.forall_mem_cons.mpr ⟨bound,range⟩⟩

theorem fromWire (valid : FSE.Fits n (distribution d ks)) (le : ks.length ≤ ev.length)
    (tag : ∀ x ∈ ks, x ≤ d+1)
    (needed : ∀ i x, ev[i]? = some x → x.required → 0 < massAt (distribution d ks) i) :
    Admissible d ev ks := by
  induction ev generalizing ks n with
  | nil =>
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
    subst ks;exact .empty
  | cons e ev ih =>
    have later := needed 0 e rfl
    cases ks with
    | nil =>
      have off : e.required = false := Bool.eq_false_iff.mpr (fun h => Nat.lt_irrefl 0 (later h))
      exact .implicitEnd off (ih valid (Nat.zero_le _) tag
        (fun i x hit live => needed (i+1) x hit live))
    | cons k ks =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp tag
      change FSE.Fits n (count d k :: distribution d ks) at valid
      rw [FSE.Fits] at valid
      have next := ih valid.2.2.2 (Nat.le_of_succ_le_succ le) tail
        (fun i x hit h => needed (i+1) x hit h)
      by_cases empty : k = 0
      · subst k
        have zero : count d 0 = 0 := by simp [count]
        have off : e.required = false := by
          simp [massAt,distribution,zero] at later
          exact later
        have ne : ks ≠ [] := by
          intro nil
          subst ks
          have last : n - (count d 0).natAbs = 0 := valid.2.2.2
          rw [zero,Int.natAbs_zero,Nat.sub_zero] at last;omega
        exact .hole off ne next
      · exact .live (by omega) head next

theorem observed {i j : Nat} {bs : Bits} (pos : 4 ≤ d) (valid : FSE.Fits (2^d) ps)
    (enc : Dual (build d ps) i j bs ws) : ∀ s ∈ ws, 0 < massAt ps s := by
  have one {index : Nat} {cell : Cell} (found : (build d ps).cells[index]? = some cell) :
      0 < massAt ps cell.symbol := by
    have mem := Table.source_mem (sym := cell.symbol) (b := cell.interval) found
    have seen := List.length_pos_iff.mpr (List.ne_nil_of_mem mem)
    have len : (symbols d ps).toList.length = 2^d := by simp [symbols,scatter_size]
    rwa [built_source pos valid,
      (positions_spec _ _ _ (Nat.le_of_eq len.symm)).1,List.take_of_length_le (Nat.le_of_eq len),
      symbols_count pos valid] at seen
  induction enc with
  | final x y _ => exact List.forall_mem_cons.mpr ⟨one x,by simpa using one y⟩
  | next edge _ ih =>
    obtain ⟨_,atI,_⟩ := edge
    exact List.forall_mem_cons.mpr ⟨one atI,ih⟩

theorem admissible {header data : Bytes} (ok : DescriptionSpec 6 12 ⟨d,ps⟩ header)
    (valid : PowerTable d ps) (hit : DuoPayload (build d ps) ws data) :
    ∃ ks, distribution d ks = ps ∧ Feasible d (wants ws) ks := by
  have lo : 5 ≤ d := ok.valid.1
  obtain ⟨ks,eq,tags⟩ := represent valid
  obtain ⟨_,_,_,_,_,_,_,_,proof,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,_,dual,_⟩ := hit
  have fit : FSE.Fits (2^d) ps := proof.fits
  have got := observed (d := d) (by omega) fit dual
  refine ⟨ks,eq,fromWire (n := 2^d) (eq.symm ▸ fit) ?_ tags ?_,?_⟩
  · have size : ps.length ≤ 12 := by assumption
    rw [← eq,distribution,List.length_map] at size
    rwa [wants_length]
  · intro i x found required
    rw [wants,List.getElem?_map] at found
    obtain ⟨j,m,rfl⟩ := Option.map_eq_some_iff.mp found
    have same : j = i := by
      obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp m
      rw [List.getElem_range] at e;exact e.symm
    subst j;rw [eq]
    exact got _ (of_decide_eq_true required)
  · rw [mass,eq];exact proof.mass

end RCompress.Zstd.FSE.Sparse
