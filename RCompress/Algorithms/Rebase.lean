import RCompress.Reference.Stream
import RCompress.Algorithms.CloseIndex

namespace RCompress.LZ.HashIndex

theorem rebase_hash (slots : Nat) (old xs : Bytes) (i : Nat) :
    hash slots (old++xs).toArray (old.length+i) = hash slots xs.toArray i := by
  have shift (j : Nat) : ((old++xs).toArray)[old.length+j]? = xs.toArray[j]? := by
    rw [List.getElem?_toArray,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_toArray]
  simp only [hash,Nat.add_assoc old.length i,shift]

theorem split_earlier (p q : Nat → Nat) (offset i depth : Nat)
    (eq : ∀ j, p (offset+j) = q j) :
    ∃ tail, (earlier p (p (offset+i)) (offset+i)).take depth =
        ((earlier q (q i) i).take depth).map (offset+·) ++ tail ∧
      ∀ j ∈ tail, j < offset := by
  rw [eq]
  simp only [earlier,List.range_add (n := offset) (m := i),List.reverse_append,
    ← List.map_reverse,List.filter_append,List.filter_map]
  have same : (fun x => p x == q i) ∘ (offset+·) = (fun x => q x == q i) := by
    funext j;simp [eq]
  rw [same,List.take_append,← List.map_take]
  refine ⟨_,rfl,?_⟩
  intro j mem
  have hit := (List.mem_filter.mp (List.take_subset _ _ mem)).1
  exact List.mem_range.mp (List.mem_reverse.mp hit)

theorem split_row (slots depth : Nat) (old xs : Bytes) {i : Nat} (live : i < xs.length) :
    ∃ tail,
      (row (build slots (old++xs).toArray) (old.length+i)).take depth =
        ((row (build slots xs.toArray) i).take depth).map (old.length+·) ++ tail ∧
      ∀ j ∈ tail, j < old.length := by
  rw [(correct slots (old++xs).toArray).2 _ (by simp [live]),
    (correct slots xs.toArray).2 i (by simpa using live)]
  exact split_earlier _ _ _ _ _ (rebase_hash slots old xs)

end RCompress.LZ.HashIndex

namespace RCompress.LZ.Graph

variable {old xs : Bytes} {i slots depth : Nat} {p : Limits} {t : Token} {ts : List Token}

theorem drop_history (win : p.window ≤ xs.length) :
    retain p.window (old++xs) = retain p.window xs := by
  rw [retain,retain,List.length_append,show old.length+xs.length-p.window =
    old.length+(xs.length-p.window) by omega,← List.drop_drop,List.drop_left]

theorem trim_edge (safe : old = [] ∨ p.window ≤ i) (fit : i ≤ xs.length) :
    Edge p (old++xs).toArray (old.length+i) t ↔ Edge p xs.toArray i t := by
  rcases safe with rfl | win
  · simp
  have b : before (old++xs).toArray (old.length+i) = old ++ before xs.toArray i := by
    simp [before,List.take_add]
  have r : remaining (old++xs).toArray (old.length+i) = remaining xs.toArray i := by
    simp [remaining,← List.drop_drop]
  have w : p.window ≤ (before xs.toArray i).length := by rw [before_length];simp [fit,win]
  rw [Edge,b,r,Edge,← step_retain,drop_history w,step_retain]

theorem trim_allowed (safe : old = [] ∨ p.window ≤ i) (fit : i ≤ xs.length) :
    (indexed p (old++xs).toArray slots depth).Allowed (old.length+i) t ↔
    (indexed p xs.toArray slots depth).Allowed i t := by
  simp only [Allowed,indexed,visits,trim_edge safe fit]
  apply and_congr_right
  intro valid
  cases t with
  | lit => trivial
  | copy d n =>
    have move := valid.move
    have live : i < xs.length := by simp only [List.size_toArray] at move;omega
    have le := (edge_copy.mp valid).2.2.1
    obtain ⟨extra,split,expired⟩ := HashIndex.split_row slots depth old xs live
    dsimp only
    rw [split,show old.length+i-d = old.length+(i-d) by omega]
    simp only [List.mem_append,List.mem_map,Nat.add_right_inj,exists_eq_right]
    exact or_iff_left (fun m => by have := expired _ m;omega)

theorem trim_route (safe : old = [] ∨ p.window ≤ i) (fit : i ≤ xs.length) :
    (indexed p (old++xs).toArray slots depth).Route (old.length+i) ts ↔
    (indexed p xs.toArray slots depth).Route i ts := by
  induction ts generalizing i with
  | nil => simp [Route,indexed]
  | cons t ts ih =>
    rw [Route,Route,trim_allowed safe fit,Nat.add_assoc]
    apply and_congr_right
    intro hit
    have room := hit.1.move.2
    simp only [indexed,List.size_toArray] at room
    exact ih (safe.imp_right (fun bound => by omega)) room

theorem retained (h xs : Bytes) (p : Limits) (slots depth : Nat) (ts : List Token) :
    (indexed p (h++xs).toArray slots depth).Route h.length ts ↔
    (indexed p (retain p.window h ++ xs).toArray slots depth).Route (retain p.window h).length ts := by
  let old := h.take (h.length-p.window)
  have concat : old ++ retain p.window h = h := List.take_append_drop ..
  have total := congrArg List.length concat
  rw [List.length_append] at total
  have safe : old = [] ∨ p.window ≤ (retain p.window h).length := by
    rw [retain_length]
    by_cases enough : p.window ≤ h.length
    · right;omega
    · left;unfold old;rw [Nat.sub_eq_zero_of_le (by omega),List.take_zero]
  have eq := trim_route (p := p) (slots := slots) (depth := depth) (ts := ts)
    (xs := retain p.window h ++ xs) safe (by simp)
  rwa [← List.append_assoc,concat,total] at eq

end RCompress.LZ.Graph
