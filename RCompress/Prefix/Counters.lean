import RCompress.Prefix.Book

/-!
Canonical emission by incrementing one counter per width. The baseline
numeral function independently counts earlier widths for each symbol.
-/
namespace RCompress.PrefixCode
open Wire

def counters (o : Order) (ws : List Nat) (depth : Nat) :=
  ((List.range (depth+1)).map (base o ws)).toArray

def assign (start : Nat) (next : Array Nat) : List Nat → List (Nat × Bits)
  | [] => []
  | w :: ws =>
    if w = 0 then assign (start+1) next ws
    else
      let n := next[w]?.getD 0
      (start,high w n) :: assign (start+1) (next.setIfInBounds w (n+1)) ws

def Arena (ws : List Nat) (next : Array Nat) := ∀ w ∈ ws, w < next.size

variable {ws : List Nat} {next : Array Nat} {i s depth : Nat} {bits : Bits}

theorem assign_at (safe : Arena ws next) (start i : Nat) :
    (start+i,bits) ∈ assign start next ws ↔
    ∃ w, Present ws i w ∧ bits = high w (next[w]?.getD 0 + (ws.take i).count w) := by
  induction ws generalizing start i next with
  | nil => simp [assign,Present]
  | cons w ws ih =>
    have tail : Arena ws next := fun v h => safe v (List.mem_cons_of_mem _ h)
    have upd : Arena ws (next.setIfInBounds w (next[w]?.getD 0+1)) := by
      intro v h
      simpa using tail v h
    have later (j : Nat) (a : Array Nat) : ∀ y b, (y,b) ∈ assign j a ws → j ≤ y := by
      clear tail safe upd ih
      induction ws generalizing j a with
      | nil => simp [assign]
      | cons z zs h =>
        intro y b mem
        rw [assign] at mem
        split at mem
        · exact Nat.le_of_succ_le (h _ _ _ _ mem)
        · rcases List.mem_cons.mp mem with eq | t
          · exact Nat.le_of_eq (congrArg Prod.fst eq.symm)
          · exact Nat.le_of_succ_le (h _ _ _ _ t)
    cases i with
    | zero =>
      by_cases z : w = 0
      · simp [assign,z,Present,and_assoc]
        exact fun h => Nat.not_succ_le_self _ (later _ _ _ _ h)
      · have pos : 0 < w := by omega
        have none : (start,bits) ∉ assign (start+1)
            (next.setIfInBounds w (next[w]?.getD 0+1)) ws :=
          fun h => Nat.not_succ_le_self _ (later _ _ _ _ h)
        simp [assign,z,Present,none,pos,and_assoc]
    | succ i =>
      have shift : start+(i+1) = start+1+i := by omega
      by_cases z : w = 0
      · subst w
        rw [assign,ite_eq_left rfl,shift,ih tail]
        simp only [Present,List.getElem?_cons_succ,List.take_succ_cons,List.count_cons]
        apply exists_congr
        intro v
        by_cases pos : 0 < v
        · simp [show 0 ≠ v by omega]
        · simp [pos]
      · rw [assign,ite_eq_right z, List.mem_cons, or_iff_right (by simp),shift,ih upd]
        simp only [Present,List.getElem?_cons_succ,List.take_succ_cons,List.count_cons,
          Array.getElem?_setIfInBounds]
        apply exists_congr
        intro v
        by_cases eq : w = v
        · subst v
          have bound := safe w (by simp)
          simp [bound,Nat.add_assoc,Nat.add_comm]
        · simp [eq]

def fastEntries (o : Order) (ws : List Nat) (depth : Nat) :=
  assign 0 (counters o ws depth) ws

theorem fast_shape (o : Order) (ok : Fits ws depth) :
    (s,bits) ∈ fastEntries o ws depth ↔ Shape o ws s bits := by
  have safe : Arena ws (counters o ws depth) := by
    intro n mem
    have := ok.2 n mem
    simp [counters]; omega
  have e := assign_at (bits := bits) safe 0 s
  rw [Nat.zero_add] at e
  rw [fastEntries,e,Shape]
  apply exists_congr
  intro w
  by_cases present : Present ws s w
  · have lt : w < depth+1 := Nat.lt_succ_of_le (present.depth_le ok)
    have get : (counters o ws depth)[w]? = some (base o ws w) := by
      simp only [counters,List.getElem?_toArray,List.getElem?_map,List.getElem?_range lt]
      rfl
    rw [prefix_iff]
    rw [get, and_iff_right (numeral_fits o ok present)]
    rfl
  · simp [present]

theorem fast_free (o : Order) (ok : Fits ws depth) : Tree.Free (fastEntries o ws depth) := by
  intro i a ha j b hb
  exact prefix_free ok ((fast_shape o ok).mp ha) ((fast_shape o ok).mp hb)

def fastBook (o : Order) (ws : List Nat) {depth : Nat} (ok : Fits ws depth) : Alphabet where
  shape := Shape o ws
  active s := 0 < width ws s
  word := word o ws
  parse := (Tree.compile (fastEntries o ws depth)).read
  encoding := word_shape ok
  reading := by
    intro bs x rest
    rw [Tree.compile_exact (fast_free o ok)]
    simp only [fast_shape o ok]
  progress := fun h => by simpa [word] using h

end RCompress.PrefixCode
